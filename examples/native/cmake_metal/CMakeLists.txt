cmake_minimum_required(VERSION 3.20)
project(airlean_cmake_metal LANGUAGES OBJCXX)

set(CMAKE_OBJCXX_STANDARD 17)

set(METAL_SRC "${CMAKE_CURRENT_SOURCE_DIR}/kernel.metal")
set(METAL_AIR "${CMAKE_CURRENT_BINARY_DIR}/kernel.air")
set(METAL_LIB "${CMAKE_CURRENT_BINARY_DIR}/default.metallib")

add_custom_command(
  OUTPUT "${METAL_AIR}"
  COMMAND xcrun -sdk macosx metal -c "${METAL_SRC}" -o "${METAL_AIR}"
  DEPENDS "${METAL_SRC}"
  COMMENT "Compiling Metal shader to AIR"
)
add_custom_command(
  OUTPUT "${METAL_LIB}"
  COMMAND xcrun -sdk macosx metallib "${METAL_AIR}" -o "${METAL_LIB}"
  DEPENDS "${METAL_AIR}"
  COMMENT "Linking default.metallib"
)
add_custom_target(default_metallib ALL DEPENDS "${METAL_LIB}")

add_executable(metal_test main.mm)
add_dependencies(metal_test default_metallib)
target_compile_definitions(metal_test PRIVATE METALLIB_PATH="${METAL_LIB}")
target_link_libraries(metal_test PRIVATE "-framework Foundation" "-framework Metal")

enable_testing()
add_test(NAME metal_vec_add COMMAND metal_test)
