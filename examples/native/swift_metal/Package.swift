// swift-tools-version: 5.9
import PackageDescription

let package = Package(
    name: "MetalCheck",
    platforms: [.macOS(.v13)],
    targets: [
        .executableTarget(name: "MetalCheck"),
    ]
)
