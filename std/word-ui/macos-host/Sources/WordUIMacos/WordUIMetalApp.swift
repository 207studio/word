import AppKit
import CWordUI
import Metal
import MetalKit
import simd

// MARK: - GPU Data Structures (16-byte aligned, matching inline MSL layout)

private struct UIUniforms {
    var viewportSize: SIMD2<Float>
    var _pad: SIMD2<Float> = .zero
}

private struct UIQuadInstance {
    var rect: SIMD4<Float>        // (x, y, w, h) in logical top-left pixels from WORD
    var fillColor: SIMD4<Float>   // RGBA
    var borderColor: SIMD4<Float> // RGBA
    var params: SIMD4<Float>      // (cornerRadius, borderWidth, 0, 0)
}

// MARK: - Inline Metal Shading Language (MSL) Pipeline

private let wordUIMetalShaderSource = """
#include <metal_stdlib>
using namespace metal;

struct UIUniforms {
    float2 viewportSize;
    float2 _pad;
};

struct UIQuadInstance {
    float4 rect;        // (x, y, w, h)
    float4 fillColor;   // RGBA
    float4 borderColor; // RGBA
    float4 params;      // (cornerRadius, borderWidth, 0, 0)
};

struct VertexOut {
    float4 position [[position]];
    float2 localPos;
    float2 size;
    float4 fillColor;
    float4 borderColor;
    float cornerRadius;
    float borderWidth;
};

constant float2 kUnitQuad[6] = {
    float2(0.0, 0.0),
    float2(1.0, 0.0),
    float2(0.0, 1.0),
    float2(1.0, 0.0),
    float2(1.0, 1.0),
    float2(0.0, 1.0)
};

vertex VertexOut word_ui_vertex(
    uint vertexId [[vertex_id]],
    uint instanceId [[instance_id]],
    constant UIUniforms &uniforms [[buffer(0)]],
    constant UIQuadInstance *instances [[buffer(1)]]
) {
    UIQuadInstance q = instances[instanceId];
    float2 uv = kUnitQuad[vertexId];
    float2 pixelPos = q.rect.xy + uv * q.rect.zw;

    float2 ndc;
    ndc.x = (pixelPos.x / uniforms.viewportSize.x) * 2.0 - 1.0;
    ndc.y = 1.0 - (pixelPos.y / uniforms.viewportSize.y) * 2.0;

    VertexOut out;
    out.position = float4(ndc, 0.0, 1.0);
    out.localPos = uv * q.rect.zw;
    out.size = q.rect.zw;
    out.fillColor = q.fillColor;
    out.borderColor = q.borderColor;
    out.cornerRadius = q.params.x;
    out.borderWidth = q.params.y;
    return out;
}

static float sdRoundedBox(float2 p, float2 halfSize, float radius) {
    float r = min(radius, min(halfSize.x, halfSize.y));
    float2 d = abs(p) - (halfSize - float2(r));
    return length(max(d, 0.0)) + min(max(d.x, d.y), 0.0) - r;
}

fragment float4 word_ui_fragment(VertexOut in [[stage_in]]) {
    float2 halfSize = in.size * 0.5;
    float2 p = in.localPos - halfSize;
    float dist = sdRoundedBox(p, halfSize, in.cornerRadius);

    float aa = max(fwidth(dist), 0.75);
    float outerAlpha = 1.0 - smoothstep(-aa, aa, dist);
    if (outerAlpha <= 0.001) {
        discard_fragment();
    }

    float4 color = in.fillColor;
    if (in.borderWidth > 0.0) {
        float innerMask = 1.0 - smoothstep(-in.borderWidth - aa, -in.borderWidth + aa, dist);
        color = mix(in.borderColor, in.fillColor, innerMask);
    }

    return float4(color.rgb, color.a * outerAlpha);
}
"""

// MARK: - WORD C11 ABI Bridge (ZERO layout math in Swift)

private enum WordUIBridge {
    static func clampedViewport(_ size: CGSize) -> (w: Int64, h: Int64) {
        let w = min(max(Int64(size.width.rounded()), 240), 4096)
        let h = min(max(Int64(size.height.rounded()), 240), 4096)
        return (w, h)
    }

    static func layoutRect(vpW: Int64, vpH: Int64, platform: Int64, itemId: Int64) -> SIMD4<Float> {
        let x = CWordUI.layout_rect_field(vpW, vpH, platform, itemId, 0)
        let y = CWordUI.layout_rect_field(vpW, vpH, platform, itemId, 1)
        let w = CWordUI.layout_rect_field(vpW, vpH, platform, itemId, 2)
        let h = CWordUI.layout_rect_field(vpW, vpH, platform, itemId, 3)
        return SIMD4<Float>(Float(x), Float(y), Float(w), Float(h))
    }

    static func hitCard(vpW: Int64, vpH: Int64, platform: Int64, px: Int64, py: Int64) -> Int64 {
        CWordUI.hit_card(vpW, vpH, platform, px, py)
    }

    static func safeAreaInsets(platform: Int64) -> (top: Int64, bottom: Int64) {
        let top = CWordUI.safe_area_inset(platform, 0)
        let bottom = CWordUI.safe_area_inset(platform, 2)
        return (top, bottom)
    }

    static func isPrimaryMod(platform: Int64, flags: NSEvent.ModifierFlags) -> Bool {
        var mask: Int64 = 0
        if flags.contains(.control) { mask |= 1 }
        if flags.contains(.command) { mask |= 2 }
        return CWordUI.is_primary_mod(platform, mask) == 1
    }

    static func runSelfCheck() -> Int64 {
        CWordUI.word_ui_self_check()
    }

    static func platformName(_ id: Int64) -> String {
        switch id {
        case PlatformId_MacOS:   return "macOS"
        case PlatformId_Windows: return "Windows"
        case PlatformId_Linux:   return "Linux"
        case PlatformId_Web:     return "Web"
        case PlatformId_Android: return "Android"
        case PlatformId_IOS:     return "iOS"
        default:                 return "Platform(\(id))"
        }
    }
}

// MARK: - Interactive Metal View & Renderer

private final class WordUIMetalView: MTKView, MTKViewDelegate {
    private let commandQueue: MTLCommandQueue
    private let pipelineState: MTLRenderPipelineState

    var platformId: Int64 = PlatformId_MacOS { didSet { updateTelemetry() } }
    var hoveredCard: Int64 = -1 { didSet { if oldValue != hoveredCard { updateTelemetry() } } }
    var selectedCard: Int64 = 0 { didSet { if oldValue != selectedCard { updateTelemetry() } } }
    var lastShortcutMessage: String = "Cmd+K ready" { didSet { updateTelemetry() } }
    let selfCheckResult: Int64

    var onTelemetryChanged: ((String) -> Void)?

    init(frame: NSRect, device: MTLDevice, selfCheckResult: Int64) {
        self.selfCheckResult = selfCheckResult

        guard let queue = device.makeCommandQueue() else {
            fatalError("Failed to create Metal command queue")
        }
        self.commandQueue = queue

        do {
            let library = try device.makeLibrary(source: wordUIMetalShaderSource, options: nil)
            guard let vertexFn = library.makeFunction(name: "word_ui_vertex"),
                  let fragmentFn = library.makeFunction(name: "word_ui_fragment") else {
                fatalError("Failed to resolve Metal shader entry points")
            }

            let desc = MTLRenderPipelineDescriptor()
            desc.vertexFunction = vertexFn
            desc.fragmentFunction = fragmentFn
            desc.colorAttachments[0].pixelFormat = .bgra8Unorm
            desc.colorAttachments[0].isBlendingEnabled = true
            desc.colorAttachments[0].rgbBlendOperation = .add
            desc.colorAttachments[0].alphaBlendOperation = .add
            desc.colorAttachments[0].sourceRGBBlendFactor = .sourceAlpha
            desc.colorAttachments[0].sourceAlphaBlendFactor = .sourceAlpha
            desc.colorAttachments[0].destinationRGBBlendFactor = .oneMinusSourceAlpha
            desc.colorAttachments[0].destinationAlphaBlendFactor = .oneMinusSourceAlpha

            self.pipelineState = try device.makeRenderPipelineState(descriptor: desc)
        } catch {
            fatalError("Failed to compile WORD UI Metal pipeline: \(error)")
        }

        super.init(frame: frame, device: device)
        self.colorPixelFormat = .bgra8Unorm
        self.clearColor = MTLClearColor(red: 0.06, green: 0.07, blue: 0.10, alpha: 1.0)
        self.preferredFramesPerSecond = 60
        self.isPaused = false
        self.enableSetNeedsDisplay = false
        self.delegate = self

        let tracking = NSTrackingArea(
            rect: bounds,
            options: [.activeAlways, .inVisibleRect, .mouseMoved, .mouseEnteredAndExited],
            owner: self,
            userInfo: nil
        )
        addTrackingArea(tracking)
    }

    @available(*, unavailable)
    required init(coder: NSCoder) {
        fatalError("init(coder:) is not supported")
    }

    override var acceptsFirstResponder: Bool { true }

    private func logicalPoint(from event: NSEvent) -> (px: Int64, py: Int64) {
        let pt = convert(event.locationInWindow, from: nil)
        let topLeftY = bounds.height - pt.y
        return (Int64(pt.x.rounded()), Int64(topLeftY.rounded()))
    }

    override func mouseMoved(with event: NSEvent) {
        let (vpW, vpH) = WordUIBridge.clampedViewport(bounds.size)
        let (px, py) = logicalPoint(from: event)
        hoveredCard = WordUIBridge.hitCard(vpW: vpW, vpH: vpH, platform: platformId, px: px, py: py)
    }

    override func mouseExited(with event: NSEvent) {
        hoveredCard = -1
    }

    override func mouseDown(with event: NSEvent) {
        window?.makeFirstResponder(self)
        let (vpW, vpH) = WordUIBridge.clampedViewport(bounds.size)
        let (px, py) = logicalPoint(from: event)
        let hit = WordUIBridge.hitCard(vpW: vpW, vpH: vpH, platform: platformId, px: px, py: py)
        if hit >= 0 {
            selectedCard = hit
        }
    }

    override func keyDown(with event: NSEvent) {
        let chars = event.charactersIgnoringModifiers?.lowercased() ?? ""
        if chars == "k" {
            let isPrimary = WordUIBridge.isPrimaryMod(platform: platformId, flags: event.modifierFlags)
            lastShortcutMessage = isPrimary
                ? "Primary shortcut triggered (\(WordUIBridge.platformName(platformId)))"
                : "Non-primary modifier ignored"
            return
        }

        switch chars {
        case "1": platformId = PlatformId_MacOS
        case "2": platformId = PlatformId_Windows
        case "3": platformId = PlatformId_Linux
        case "4": platformId = PlatformId_Web
        case "5": platformId = PlatformId_Android
        case "6": platformId = PlatformId_IOS
        default: super.keyDown(with: event)
        }
    }

    func updateTelemetry() {
        let (vpW, vpH) = WordUIBridge.clampedViewport(bounds.size)
        let insets = WordUIBridge.safeAreaInsets(platform: platformId)
        let summary = "WORD v2.1 Metal · \(WordUIBridge.platformName(platformId)) \(vpW)x\(vpH) · SafeArea(top=\(insets.top), bot=\(insets.bottom)) · hit=\(hoveredCard) sel=\(selectedCard) · word_ui_self_check()=\(selfCheckResult) · \(lastShortcutMessage)"
        onTelemetryChanged?(summary)
    }

    func mtkView(_ view: MTKView, drawableSizeWillChange size: CGSize) {
        updateTelemetry()
    }

    func draw(in view: MTKView) {
        guard let drawable = currentDrawable,
              let renderPass = currentRenderPassDescriptor,
              let commandBuffer = commandQueue.makeCommandBuffer(),
              let encoder = commandBuffer.makeRenderCommandEncoder(descriptor: renderPass) else {
            return
        }

        let (vpW, vpH) = WordUIBridge.clampedViewport(bounds.size)
        var uniforms = UIUniforms(viewportSize: SIMD2<Float>(Float(vpW), Float(vpH)))

        // Query all 8 layout items directly from WORD's compiled Mach-O ARM64 object.
        var quads: [UIQuadInstance] = []
        quads.reserveCapacity(8)

        for itemId: Int64 in 0...7 {
            let rect = WordUIBridge.layoutRect(vpW: vpW, vpH: vpH, platform: platformId, itemId: itemId)
            if rect.z <= 0 || rect.w <= 0 { continue }

            let (fill, border, radius, stroke) = style(for: itemId)
            quads.append(UIQuadInstance(
                rect: rect,
                fillColor: fill,
                borderColor: border,
                params: SIMD4<Float>(radius, stroke, 0, 0)
            ))
        }

        encoder.setRenderPipelineState(pipelineState)
        encoder.setVertexBytes(&uniforms, length: MemoryLayout<UIUniforms>.stride, index: 0)
        if !quads.isEmpty {
            encoder.setVertexBytes(
                quads,
                length: MemoryLayout<UIQuadInstance>.stride * quads.count,
                index: 1
            )
            encoder.drawPrimitives(
                type: .triangle,
                vertexStart: 0,
                vertexCount: 6,
                instanceCount: quads.count
            )
        }

        encoder.endEncoding()
        commandBuffer.present(drawable)
        commandBuffer.commit()
    }

    private func style(for itemId: Int64) -> (SIMD4<Float>, SIMD4<Float>, Float, Float) {
        switch itemId {
        case 0: // Safe Area Content Container
            return (
                SIMD4<Float>(0.09, 0.11, 0.15, 1.0),
                SIMD4<Float>(0.18, 0.22, 0.30, 1.0),
                0.0,
                1.0
            )
        case 1: // Sidebar
            return (
                SIMD4<Float>(0.12, 0.15, 0.21, 1.0),
                SIMD4<Float>(0.24, 0.29, 0.39, 1.0),
                10.0,
                1.25
            )
        case 2: // Top Header Bar
            return (
                SIMD4<Float>(0.14, 0.18, 0.26, 1.0),
                SIMD4<Float>(0.29, 0.38, 0.56, 1.0),
                10.0,
                1.25
            )
        case 3...6: // 4 Responsive Metric Cards (2x2 grid)
            let cardIdx = itemId - 3
            if cardIdx == selectedCard {
                return (
                    SIMD4<Float>(0.18, 0.30, 0.52, 1.0),
                    SIMD4<Float>(0.42, 0.68, 1.00, 1.0),
                    12.0,
                    2.0
                )
            } else if cardIdx == hoveredCard {
                return (
                    SIMD4<Float>(0.16, 0.22, 0.33, 1.0),
                    SIMD4<Float>(0.36, 0.52, 0.80, 1.0),
                    12.0,
                    1.5
                )
            } else {
                return (
                    SIMD4<Float>(0.13, 0.16, 0.23, 1.0),
                    SIMD4<Float>(0.24, 0.30, 0.41, 1.0),
                    12.0,
                    1.25
                )
            }
        case 7: // Bottom Status Bar
            return (
                SIMD4<Float>(0.11, 0.14, 0.19, 1.0),
                SIMD4<Float>(0.22, 0.27, 0.36, 1.0),
                8.0,
                1.0
            )
        default:
            return (
                SIMD4<Float>(0.15, 0.15, 0.15, 1.0),
                SIMD4<Float>(0.30, 0.30, 0.30, 1.0),
                4.0,
                1.0
            )
        }
    }
}

// MARK: - AppKit Application Delegate & Entrypoint

private final class WordUIMacosDelegate: NSObject, NSApplicationDelegate {
    private var window: NSWindow?

    func applicationDidFinishLaunching(_ notification: Notification) {
        let selfCheck = WordUIBridge.runSelfCheck()

        guard let device = MTLCreateSystemDefaultDevice() else {
            fatalError("Metal is unavailable on this Mac")
        }

        let initialRect = NSRect(x: 0, y: 0, width: 900, height: 520)
        let window = NSWindow(
            contentRect: initialRect,
            styleMask: [.titled, .closable, .miniaturizable, .resizable],
            backing: .buffered,
            defer: false
        )
        window.minSize = NSSize(width: 320, height: 300)
        window.center()

        let metalView = WordUIMetalView(frame: initialRect, device: device, selfCheckResult: selfCheck)
        metalView.onTelemetryChanged = { [weak window] title in
            window?.title = title
        }
        metalView.updateTelemetry()

        window.contentView = metalView
        window.makeKeyAndOrderFront(nil)
        window.makeFirstResponder(metalView)
        self.window = window

        NSApp.activate(ignoringOtherApps: true)
    }

    func applicationShouldTerminateAfterLastWindowClosed(_ sender: NSApplication) -> Bool {
        true
    }
}

@main
private struct WordUIMetalApp {
    static func word_ui_self_check() {
        let app = NSApplication.shared
        app.setActivationPolicy(.regular)

        let delegate = WordUIMacosDelegate()
        app.delegate = delegate
        app.run()
    }
}
