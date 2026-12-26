import AppKit
import CWordUI

struct UIQuadInstance {
    var rect: SIMD4<Float>
    var fillColor: SIMD4<Float>
    var borderColor: SIMD4<Float> = .zero
    var params: SIMD4<Float>
}

struct Dashboard {
    let platform: Int64
    let width: Int64
    let height: Int64
    let quads: [UIQuadInstance]
    private static let firstCard = 3
    private var cards: Range<Int> { Self.firstCard..<quads.count }

    init(size: CGSize, platform: Int64) {
        let w = Int64(min(max(size.width.rounded(), 320), 16384))
        let h = Int64(min(max(size.height.rounded(), 240), 16384))
        self.platform = platform
        width = w
        height = h
        var words = [Int64](repeating: 0, count: 128)
        let count = words.withUnsafeMutableBufferPointer { buffer in
            let slice = word_slice_t(ptr: buffer.baseAddress, len: Int64(buffer.count))
            return word_ui_draw__render_dashboard_scene(slice, w, h, platform)
        }
        guard count >= Self.firstCard, let decoded = Self.decode(words, count: count) else {
            fatalError("Invalid WORD dashboard")
        }
        quads = decoded
    }

    static func decode(_ words: [Int64], count: Int64) -> [UIQuadInstance]? {
        let stride = Int(word_ui_core__DRAW_STRIDE)
        guard stride == 8, count >= 0, count <= words.count / stride else { return nil }
        var result: [UIQuadInstance] = []
        result.reserveCapacity(Int(count))
        for i in 0..<Int(count) {
            let base = i * stride
            let op = words[base]
            let rgba = words[base + 5]
            let radius = words[base + 6]
            guard (op == word_ui_core__DrawOp_Rect && radius == 0)
                    || (op == word_ui_core__DrawOp_RoundedRect && radius > 0),
                  radius <= word_ui_core__MAX_COORD, words[base + 7] == 0,
                  words[(base + 1)...(base + 4)].allSatisfy({ (0...word_ui_core__MAX_COORD).contains($0) }),
                  UInt32(exactly: rgba) != nil else { return nil }
            let rect = SIMD4(Float(words[base + 1]), Float(words[base + 2]),
                             Float(words[base + 3]), Float(words[base + 4]))
            let color = SIMD4(Float(rgba >> 24), Float((rgba >> 16) & 255),
                              Float((rgba >> 8) & 255), Float(rgba & 255)) / 255
            result.append(UIQuadInstance(rect: rect, fillColor: color, params: SIMD4(Float(radius), 0, 0, 0)))
        }
        return result
    }

    func hitCard(x: Int64, y: Int64) -> Int64 {
        guard x >= 0, y >= 0, x < width, y < height else { return -1 }
        for i in cards {
            let r = quads[i].rect
            var rect = word_ui_core__Rect(x: Int64(r.x), y: Int64(r.y), w: Int64(r.z), h: Int64(r.w))
            if word_ui_core__hit_test(&rect, x, y) { return Int64(i - Self.firstCard) }
        }
        return -1
    }

    func instances(hovered: Int64, selected: Int64) -> [UIQuadInstance] {
        var result = quads
        for i in cards {
            let card = Int64(i - Self.firstCard)
            if card == selected || card == hovered {
                result[i].borderColor = card == selected ? SIMD4(0.42, 0.68, 1, 1) : SIMD4(0.36, 0.52, 0.8, 1)
                result[i].params.y = card == selected ? 2 : 1.5
            }
        }
        return result
    }
}
