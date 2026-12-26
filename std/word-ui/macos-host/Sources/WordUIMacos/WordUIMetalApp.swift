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
    static func isPrimaryMod(platform: Int64, flags: NSEvent.ModifierFlags) -> Bool {
        var mask: Int64 = 0
        if flags.contains(.control) { mask |= word_ui_core__MOD_CTRL }
        if flags.contains(.command) { mask |= word_ui_core__MOD_CMD }
        return word_ui_core__is_primary_shortcut(platform, mask)
    }

    static func runSelfCheck() -> Int64 {
        word_ui_draw__word_ui_self_check()
    }

    static func platformName(_ id: Int64) -> String {
        switch id {
        case word_ui_core__PlatformId_MacOS:   return "macOS"
        case word_ui_core__PlatformId_Windows: return "Windows"
        case word_ui_core__PlatformId_Linux:   return "Linux"
        case word_ui_core__PlatformId_Web:     return "Web"
        case word_ui_core__PlatformId_Android: return "Android"
        case word_ui_core__PlatformId_IOS:     return "iOS"
        default:                 return "Platform(\(id))"
        }
    }
}

// MARK: - Interactive Metal View & Renderer

private final class WordUIMetalView: MTKView, MTKViewDelegate {
    private let commandQueue: MTLCommandQueue
    private let pipelineState: MTLRenderPipelineState

    private var dashboard: Dashboard?
    var platformId: Int64 = word_ui_core__PlatformId_MacOS { didSet { hoveredCard = -1 } }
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

        self.pipelineState = Self.makePipeline(device)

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

    private func hitCard(_ event: NSEvent) -> Int64 {
        guard let dashboard, bounds.width > 0, bounds.height > 0 else { return -1 }
        let pt = convert(event.locationInWindow, from: nil)
        let x = (pt.x - bounds.minX) / bounds.width
        let y = (isFlipped ? pt.y - bounds.minY : bounds.maxY - pt.y) / bounds.height
        return dashboard.hitCard(x: Int64(floor(x * CGFloat(dashboard.width))),
                                 y: Int64(floor(y * CGFloat(dashboard.height))))
    }

    override func mouseMoved(with event: NSEvent) {
        hoveredCard = hitCard(event)
    }

    override func mouseExited(with event: NSEvent) {
        hoveredCard = -1
    }

    override func mouseDown(with event: NSEvent) {
        window?.makeFirstResponder(self)
        let hit = hitCard(event)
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
        case "1": platformId = word_ui_core__PlatformId_MacOS
        case "2": platformId = word_ui_core__PlatformId_Windows
        case "3": platformId = word_ui_core__PlatformId_Linux
        case "4": platformId = word_ui_core__PlatformId_Web
        case "5": platformId = word_ui_core__PlatformId_Android
        case "6": platformId = word_ui_core__PlatformId_IOS
        default: super.keyDown(with: event)
        }
    }

    func updateTelemetry() {
        guard let dashboard else { return }
        let vpW = dashboard.width, vpH = dashboard.height
        let root = dashboard.quads[0].rect
        let top = Int64(root.y), bottom = vpH - top - Int64(root.w)
        let summary = "WORD v3.0.0-alpha Metal · \(WordUIBridge.platformName(dashboard.platform)) \(vpW)x\(vpH) · SafeArea(top=\(top), bot=\(bottom)) · hit=\(hoveredCard) sel=\(selectedCard) · self-check=\(selfCheckResult) · \(lastShortcutMessage)"
        onTelemetryChanged?(summary)
    }

    func mtkView(_ view: MTKView, drawableSizeWillChange size: CGSize) {
        hoveredCard = -1
    }

    func draw(in view: MTKView) {
        guard let drawable = currentDrawable,
              let renderPass = currentRenderPassDescriptor,
              let commandBuffer = commandQueue.makeCommandBuffer(),
              let encoder = commandBuffer.makeRenderCommandEncoder(descriptor: renderPass) else {
            return
        }

        let scene = Dashboard(size: bounds.size, platform: platformId)
        let changed = dashboard?.width != scene.width || dashboard?.height != scene.height
            || dashboard?.platform != scene.platform
        dashboard = scene
        if changed { updateTelemetry() }
        Self.encode(scene, hovered: hoveredCard, selected: selectedCard, pipelineState: pipelineState, encoder: encoder)
        commandBuffer.present(drawable)
        commandBuffer.commit()
    }

    private static func makePipeline(_ device: MTLDevice) -> MTLRenderPipelineState {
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
            desc.colorAttachments[0].sourceAlphaBlendFactor = .one
            desc.colorAttachments[0].destinationRGBBlendFactor = .oneMinusSourceAlpha
            desc.colorAttachments[0].destinationAlphaBlendFactor = .oneMinusSourceAlpha

            return try device.makeRenderPipelineState(descriptor: desc)
        } catch {
            fatalError("Failed to compile WORD UI Metal pipeline: \(error)")
        }
    }

    private static func encode(_ scene: Dashboard, hovered: Int64, selected: Int64,
                               pipelineState: MTLRenderPipelineState, encoder: MTLRenderCommandEncoder) {
        var uniforms = UIUniforms(viewportSize: SIMD2(Float(scene.width), Float(scene.height)))
        let quads = scene.instances(hovered: hovered, selected: selected)
        encoder.setRenderPipelineState(pipelineState)
        encoder.setVertexBytes(&uniforms, length: MemoryLayout<UIUniforms>.stride, index: 0)
        quads.withUnsafeBytes { bytes in
            encoder.setVertexBytes(bytes.baseAddress!, length: bytes.count, index: 1)
        }
        encoder.drawPrimitives(type: .triangle, vertexStart: 0, vertexCount: 6, instanceCount: quads.count)
        encoder.endEncoding()
    }

    static func smokeTest() {
        precondition(WordUIBridge.runSelfCheck() == 42)
        let scene = Dashboard(size: CGSize(width: 1280, height: 720), platform: word_ui_core__PlatformId_MacOS)
        precondition(scene.quads.count == 7 && scene.quads[0].rect == SIMD4(0, 28, 1280, 692))
        precondition(scene.quads.map { $0.params.x } == [0, 12, 10, 8, 8, 8, 8])
        precondition(scene.hitCard(x: 272, y: 428) == 3 && scene.hitCard(x: 1264, y: 428) == -1)
        let ios = Dashboard(size: CGSize(width: 390, height: 540), platform: word_ui_core__PlatformId_IOS)
        precondition(ios.quads[0].rect == SIMD4(0, 59, 390, 447) && ios.hitCard(x: 272, y: 159) == 0)
        let small = Dashboard(size: .zero, platform: word_ui_core__PlatformId_Web)
        precondition(small.width == 320 && small.height == 240 && small.quads[6].rect == SIMD4(272, 400, 32, 88))
        precondition(small.hitCard(x: 272, y: 400) == -1)
        precondition(WordUIBridge.isPrimaryMod(platform: word_ui_core__PlatformId_Web, flags: .control))
        precondition(WordUIBridge.isPrimaryMod(platform: word_ui_core__PlatformId_MacOS, flags: .command))
        precondition(!WordUIBridge.isPrimaryMod(platform: word_ui_core__PlatformId_Web, flags: .command))
        var record: [Int64] = [2, 11, 12, 13, 14, 0x12345678, 3, 0]
        let quad = Dashboard.decode(record, count: 1)?.first
        precondition(quad?.rect == SIMD4(11, 12, 13, 14) && quad?.params.x == 3)
        precondition(quad?.fillColor == SIMD4<Float>(18, 52, 86, 120) / 255)
        precondition(Dashboard.decode(record, count: -1) == nil)
        precondition(Dashboard.decode(record, count: Int64.max) == nil)
        record[0] = word_ui_core__DrawOp_ClipPush
        precondition(Dashboard.decode(record, count: 1) == nil)
        precondition(MemoryLayout<word_slice_t>.stride == 16)
        precondition(MemoryLayout<UIQuadInstance>.stride == 64 && MemoryLayout<UIUniforms>.stride == 16)
        print("WORD self-check=42, 7 DrawCmd instances, hit and shortcut checks passed")
        guard let device = MTLCreateSystemDefaultDevice() else {
            print("No Metal device, skipping offscreen render")
            return
        }
        let desc = MTLTextureDescriptor.texture2DDescriptor(pixelFormat: .bgra8Unorm, width: Int(scene.width),
                                                           height: Int(scene.height), mipmapped: false)
        desc.storageMode = .shared
        desc.usage = .renderTarget
        let texture = device.makeTexture(descriptor: desc)!
        let pass = MTLRenderPassDescriptor()
        pass.colorAttachments[0].texture = texture
        pass.colorAttachments[0].loadAction = .clear
        pass.colorAttachments[0].storeAction = .store
        let buffer = device.makeCommandQueue()!.makeCommandBuffer()!
        let encoder = buffer.makeRenderCommandEncoder(descriptor: pass)!
        encode(scene, hovered: -1, selected: 0, pipelineState: makePipeline(device), encoder: encoder)
        buffer.commit()
        buffer.waitUntilCompleted()
        precondition(buffer.status == .completed)
        func pixel(_ x: Int, _ y: Int) -> UInt32 {
            var bgra: UInt32 = 0
            texture.getBytes(&bgra, bytesPerRow: 4, from: MTLRegionMake2D(x, y, 1, 1), mipmapLevel: 0)
            return bgra
        }
        precondition(pixel(250, 100) == 0xff0f172a && pixel(10, 100) == 0xff1e1e1e)
        precondition(pixel(300, 60) == 0xff3333ff && pixel(272, 44) == 0xff0f172a)
        for y in [150, 250, 350, 450] { precondition(pixel(300, y) == 0xff444444) }
        print("Metal offscreen pixel checks passed")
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
    @MainActor
    static func main() {
        if CommandLine.arguments.contains("--smoke-test") {
            WordUIMetalView.smokeTest()
            return
        }
        let app = NSApplication.shared
        app.setActivationPolicy(.regular)

        let delegate = WordUIMacosDelegate()
        app.delegate = delegate
        withExtendedLifetime(delegate) { app.run() }
    }
}
