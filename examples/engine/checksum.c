#include "checksum.h"

int64_t checksum(int64_t a, int64_t b) {
    uint64_t x = (uint64_t)a ^ ((uint64_t)b * 0x9E3779B97F4A7C15ULL);
    x ^= x >> 30; x *= 0xBF58476D1CE4E5B9ULL;
    x ^= x >> 27; x *= 0x94D049BB133111EBULL;
    x ^= x >> 31;
    return (int64_t)(x & 0x7FFFFFFFFFFFFFFFULL);
}
