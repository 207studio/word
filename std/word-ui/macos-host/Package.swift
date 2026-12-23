// swift-tools-version: 5.9
import Foundation
import PackageDescription

let packageDir = URL(fileURLWithPath: #filePath).deletingLastPathComponent().path
let wordUiObjectPath = "\(packageDir)/Sources/CWordUI/libword_ui.macos.arm64.o"

let package = Package(
    name: "WordUIMacosHost",
    platforms: [
        .macOS(.v14),
    ],
    products: [
        .executable(
            name: "WordUIMacos",
            targets: ["WordUIMacos"]
        ),
    ],
    targets: [
        .systemLibrary(
            name: "CWordUI",
            path: "Sources/CWordUI/include"
        ),
        .executableTarget(
            name: "WordUIMacos",
            dependencies: ["CWordUI"],
            path: "Sources/WordUIMacos",
            linkerSettings: [
                .unsafeFlags([wordUiObjectPath]),
                .linkedFramework("AppKit"),
                .linkedFramework("Metal"),
                .linkedFramework("MetalKit"),
                .linkedFramework("QuartzCore"),
            ]
        ),
    ]
)
