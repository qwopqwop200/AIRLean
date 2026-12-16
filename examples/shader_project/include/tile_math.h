#pragma once

#ifndef STENCIL_RADIUS
#define STENCIL_RADIUS 1
#endif

inline uint clamp_u32(uint idx, uint n) {
    return idx < n ? idx : (n - 1);
}
