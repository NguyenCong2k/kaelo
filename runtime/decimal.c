/* Numbers to decimal digits and back, exact, and the same whatever language the system is set to. Part of runtime.c.

   Writing: Raffaello Giulietti, "The Schubfach way to render doubles". Reading: Daniel Lemire, "Number parsing at a
   gigabyte per second". `powers` comes from runtime/cache.py: the first 128 bits of 10^-342 ... 10^324, cut off. */
typedef unsigned __int128 Wide;
typedef struct { U hi, lo; } Power;
static const Power powers[] = {
#include "powers.h"
};
static int log2_pow10(int k) { return (k * 1741647) >> 19; }

/* ---- a large number, for the few cases that 128 bits do not decide ---- */
typedef struct { int n; unsigned d[256]; } Big;
static void big_set(Big *b, U v) { b->d[0] = (unsigned)v; b->d[1] = (unsigned)(v >> 32); b->n = v >> 32 ? 2 : v ? 1 : 0; }
static void big_grow(Big *b, unsigned by, unsigned more) {
    U carry = more;
    for (int i = 0; i < b->n; i++) { carry += (U)b->d[i] * by; b->d[i] = (unsigned)carry; carry >>= 32; }
    if (carry) b->d[b->n++] = (unsigned)carry;
}
static void big_times_10(Big *b, int k) {
    for (; k >= 9; k -= 9) big_grow(b, 1000000000, 0);
    for (; k > 0; k--) big_grow(b, 10, 0);
}
static void big_shift(Big *b, int by) {
    int words = by / 32;
    if (!b->n) return;
    big_grow(b, 1u << by % 32, 0);
    if (!words) return;
    for (int i = b->n; i--;) b->d[i + words] = b->d[i];
    for (int i = 0; i < words; i++) b->d[i] = 0;
    b->n += words;
}
static int big_compare(const Big *a, const Big *b) {
    if (a->n != b->n) return a->n < b->n ? -1 : 1;
    for (int i = a->n; i--;) if (a->d[i] != b->d[i]) return a->d[i] < b->d[i] ? -1 : 1;
    return 0;
}
/* The last nine digits, which are taken off. */
static unsigned big_digits(Big *b) {
    U rest = 0;
    for (int i = b->n; i--;) { rest = rest << 32 | b->d[i]; b->d[i] = (unsigned)(rest / 1000000000); rest %= 1000000000; }
    while (b->n && !b->d[b->n - 1]) b->n--;
    return (unsigned)rest;
}

/* ---- writing ---- */
/* Every number ends here: at the end of the text `into`, or as a new text when that is 0. */
static U give(U into, const Byte *p, U n) {
    if (!into) return text_make(p, n);
    text_push_bytes((Text *)into, p, n);
    return 0;
}
/* The digits of n, so that they end at `end`. */
static Byte *put_digits(Byte *end, U n) {
    static const Byte pairs[201] =
        "00010203040506070809101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354"
        "555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899";
    while (n >= 100) { U q = n / 100; end -= 2; __builtin_memcpy(end, pairs + 2 * (n - 100 * q), 2); n = q; }
    if (n >= 10) { end -= 2; __builtin_memcpy(end, pairs + 2 * n, 2); } else *--end = (Byte)('0' + n);
    return end;
}
static U times_power(Power g, U c) {
    Wide x = (Wide)g.lo * c, y = (Wide)g.hi * c + (U)(x >> 64);
    return (U)(y >> 64) | ((U)y > 1);
}
/* The shortest decimal number *digits * 10^*exponent that reads back as c * 2^q, and of those the nearest one.
   `edge`: the number below is only half as far away as the one above. */
static void shortest(U c, int q, int edge, U *digits, int *exponent) {
    U odd = c & 1;
    if (q <= 0 && q > -53 && !(c & ((1ULL << -q) - 1))) { *digits = c >> -q; *exponent = 0; return; }
    int k = (q * 1262611 - (edge ? 524031 : 0)) >> 22;
    int h = q + log2_pow10(-k) + 1;
    Power g = powers[342 - k];
    if (-k < 0 || -k > 55) { g.lo++; g.hi += !g.lo; }  /* rounded up */
    U low = times_power(g, (4 * c - 2 + edge) << h) + odd, at = times_power(g, 4 * c << h), high = times_power(g, (4 * c + 2) << h) - odd;
    U s = at / 4;
    if (s >= 10) {
        U t = s / 10;
        int down = low <= 40 * t, up = 40 * t + 40 <= high;
        if (down != up) { *digits = t + up; *exponent = k + 1; return; }
    }
    int down = low <= 4 * s, up = 4 * s + 4 <= high;
    U mid = 4 * s + 2;
    *digits = s + (down != up ? up : at > mid || (at == mid && (s & 1)));
    *exponent = k;
}
/* As %g does: 1e+15 from `width` digits on, and 0.0001 but 1e-05. */
static U shown(int negative, U digits, int exponent, int width, U into) {
    Byte b[64], *end = b + 48, *p;
    while (digits >= 10 && digits % 10 == 0) { digits /= 10; exponent++; }
    p = put_digits(end, digits);
    int n = (int)(end - p), top = exponent + n - 1;
    if (n > width) width = n;
    if (top < -4 || top >= width) {
        if (n > 1) { p--; p[0] = p[1]; p[1] = '.'; }
        *end++ = 'e';
        *end++ = top < 0 ? '-' : '+';
        U size = (U)(top < 0 ? -top : top);
        Byte e[24], *at = put_digits(e + 24, size);
        if (size < 10) *--at = '0';
        while (at < e + 24) *end++ = *at++;
    } else if (exponent >= 0) {
        while (exponent--) *end++ = '0';
    } else if (top >= 0) {
        p--;
        for (int i = 0; i <= top; i++) p[i] = p[i + 1];
        p[top + 1] = '.';
    } else {
        for (int i = top + 1; i < 0; i++) *--p = '0';
        *--p = '.';
        *--p = '0';
    }
    if (negative) *--p = '-';
    return give(into, p, (U)(end - p));
}
static U special(int negative, U fraction, U into) {
    const char *name = fraction ? "nan" : negative ? "-inf" : "inf";
    return give(into, (const Byte *)name, !fraction && negative ? 4 : 3);
}
U text_u64(U n, U into) {
    Byte b[20], *p = put_digits(b + 20, n);
    return give(into, p, (U)(b + 20 - p));
}
U text_i64(long long n, U into) {
    Byte b[24], *p = put_digits(b + 24, n < 0 ? 0 - (U)n : (U)n);
    if (n < 0) *--p = '-';
    return give(into, p, (U)(b + 24 - p));
}
U text_f64(double x, U into) {
    U bits, digits = 0;
    int e, exponent = 0;
    __builtin_memcpy(&bits, &x, 8);
    U fraction = bits & ((1ULL << 52) - 1);
    e = bits >> 52 & 2047;
    if (e == 2047) return special((int)(bits >> 63), fraction, into);
    if (bits << 1) shortest(e ? fraction | 1ULL << 52 : fraction, (e ? e : 1) - 1075, !fraction && e > 1, &digits, &exponent);
    return shown((int)(bits >> 63), digits, exponent, 15, into);
}
U text_f32(float x, U into) {
    unsigned bits;
    U digits = 0;
    int e, exponent = 0;
    __builtin_memcpy(&bits, &x, 4);
    unsigned fraction = bits & ((1u << 23) - 1);
    e = bits >> 23 & 255;
    if (e == 255) return special((int)(bits >> 31), fraction, into);
    if (bits << 1) shortest(e ? fraction | 1u << 23 : fraction, (e ? e : 1) - 150, !fraction && e > 1, &digits, &exponent);
    return shown((int)(bits >> 31), digits, exponent, 6, into);
}
/* The number with this many digits behind the point; a half goes to the even neighbour. */
U text_fixed(double x, U places, U into) {
    U bits;
    if (places > 60) stop("a number is written with at most 60 digits behind the point");
    __builtin_memcpy(&bits, &x, 8);
    U c = bits & ((1ULL << 52) - 1);
    int e = bits >> 52 & 2047;
    if (e == 2047) return special((int)(bits >> 63), c, into);
    if (e) c |= 1ULL << 52; else e = 1;
    e -= 1075;
    Byte b[400], *end = b + 400, *p = end;
    Wide n = 0;
    int small = places <= 19 && e <= 0 && e > -128;
    if (small) {
        U ten = 1;
        for (U i = 0; i < places; i++) ten *= 10;
        Wide all = (Wide)c * ten, rest = all - (all >> -e << -e), half = e ? (Wide)1 << (-e - 1) : 1;
        n = all >> -e;
        n += rest > half || (rest == half && (n & 1));
        small = !(n >> 64);
    }
    if (small) p = put_digits(p, (U)n);
    else {
        Big all;
        big_set(&all, c);
        big_times_10(&all, (int)places);
        if (e >= 0) big_shift(&all, e);
        else {  /* off with the last -e bits */
            int words = -e / 32, by = -e % 32, below = 0, first;
            U at = (U)-e - 1;
            first = (int)(at / 32) < all.n && all.d[at / 32] >> at % 32 & 1;
            for (int i = 0; i < all.n && i <= (int)(at / 32); i++) below |= (i < (int)(at / 32) ? all.d[i] : all.d[i] & ((1u << at % 32) - 1)) != 0;
            for (int i = words; i < all.n; i++) all.d[i - words] = (unsigned)((all.d[i] | (i + 1 < all.n ? (U)all.d[i + 1] << 32 : 0)) >> by);
            all.n = all.n > words ? all.n - words : 0;
            while (all.n && !all.d[all.n - 1]) all.n--;
            if (first && (below || (all.n && all.d[0] & 1))) {
                if (!all.n) big_set(&all, 1); else big_grow(&all, 1, 1);
            }
        }
        do {
            Byte *stop = p - 9;
            p = put_digits(p, big_digits(&all));
            while (all.n && p > stop) *--p = '0';
        } while (all.n);
    }
    while ((U)(end - p) <= places) *--p = '0';
    if (places) {
        p--;
        for (Byte *at = p; at < end - places - 1; at++) at[0] = at[1];
        end[-(long long)places - 1] = '.';
    }
    if (bits >> 63) *--p = '-';
    return give(into, p, (U)(end - p));
}

/* ---- reading ---- */
/* w * 10^q as the bits of a double; 0 when 128 bits do not decide it. */
static int nearest(U w, long long q, U *bits) {
    if (!w) { *bits = 0; return 1; }
    if (q < -342 || q > 308) return 0;
    int zeros = __builtin_clzll(w);
    long long e = ((217706 * q) >> 16) + 64 + 1023 - zeros;
    w <<= zeros;
    Power g = powers[q + 342];
    Wide x = (Wide)w * g.hi;
    U hi = (U)(x >> 64), lo = (U)x;
    if ((hi & 0x1FF) == 0x1FF && lo + w < w) {
        Wide y = (Wide)w * g.lo;
        U more = lo + (U)(y >> 64);
        hi += more < lo;
        if ((hi & 0x1FF) == 0x1FF && more + 1 == 0 && (U)y + w < w) return 0;
        lo = more;
    }
    U top = hi >> 63, m = hi >> (top + 9);
    e -= 1 ^ top;
    if (!lo && !(hi & 0x1FF) && (m & 3) == 1) return 0;
    m = (m + (m & 1)) >> 1;
    if (m >> 53) { m >>= 1; e++; }
    if (e < 1 || e > 2046) return 0;
    *bits = (U)e << 52 | (m & ((1ULL << 52) - 1));
    return 1;
}
/* The digits p[0..n), of which `dot` stand before the point, times 10^q: by comparing with the middle between two doubles. */
static __attribute__((noinline)) U nearest_slowly(const Byte *p, U n, long long q) {
    Big value, middle;
    big_set(&value, 0);
    int digits = 0, more = 0;
    for (U i = 0; i < n; i++) {
        if (p[i] == '.') continue;
        if (digits < 800) {
            if (value.n || p[i] != '0') {
                if (value.n) big_grow(&value, 10, p[i] - '0'); else big_set(&value, p[i] - '0');
                digits++;
            }
        } else { more |= p[i] != '0'; q++; }
    }
    if (!value.n || q + digits < -330) return 0;
    if (q + digits > 310) return 2047ULL << 52;
    if (more) { big_grow(&value, 10, 1); q--; }  /* a little above the 800 digits: only that matters */
    if (q > 0) big_times_10(&value, (int)q);
    Big shifted = value;
    big_shift(&shifted, 1075);
    U low = 0, high = 2047ULL << 52;
    while (low < high) {  /* the first double whose upper middle is not below the value */
        U at = low + (high - low) / 2;
        int e = (int)(at >> 52);
        U c = (at & ((1ULL << 52) - 1)) | (e ? 1ULL << 52 : 0);
        big_set(&middle, 2 * c + 1);
        if (q < 0) big_times_10(&middle, (int)-q);
        big_shift(&middle, e ? e - 1 : 0);  /* both times 2^1075 */
        int side = big_compare(&shifted, &middle);
        if (side > 0 || (!side && (at & 1))) low = at + 1; else high = at;
    }
    return low;
}
/* [+-] (digits[.digits] | .digits) [e[+-]digits] | inf | infinity | nan */
int kaelort_str_parse_f64(U h, double *out) {
    Text *t = (Text *)h;
    if (!t) return 0;
    const Byte *p = t->p;
    U n = t->len, i = 0, negative = 0, w = 0, bits, first, end;
    if (i < n && (p[i] == '+' || p[i] == '-')) negative = p[i++] == '-';
    if (word_is(p + i, n - i, "inf") || word_is(p + i, n - i, "infinity")) { bits = 2047ULL << 52; goto done; }
    if (word_is(p + i, n - i, "nan")) { bits = 4095ULL << 51; goto done; }
    long long q = 0, seen = 0, kept = 0, cut = 0;
    int point = 0;
    for (first = i; i < n; i++) {
        unsigned d = p[i] - '0';
        if (d <= 9) {
            seen++;
            if (kept < 19) { w = 10 * w + d; kept += w != 0; q -= point; }
            else { cut |= d; q += !point; }
        } else if (p[i] == '.' && !point) point = 1;
        else break;
    }
    if (!seen) return 0;
    end = i;
    long long exponent = 0;
    if (i < n && (p[i] | 32) == 'e') {
        int down = 0;
        if (++i < n && (p[i] == '+' || p[i] == '-')) down = p[i++] == '-';
        if (i == n) return 0;
        for (; i < n && p[i] >= '0' && p[i] <= '9'; i++) if (exponent < 1000000000) exponent = 10 * exponent + p[i] - '0';
        if (down) exponent = -exponent;
    }
    if (i != n) return 0;
    q += exponent;
    static const double exact[] = {1, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11, 1e12, 1e13, 1e14, 1e15, 1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22};
    if (!cut && w < 1ULL << 53 && q >= -22 && q <= 22) {  /* both are exact, so the result is rounded once */
        double x = q < 0 ? (double)w / exact[-q] : (double)w * exact[q];
        __builtin_memcpy(&bits, &x, 8);
        goto done;
    }
    U above;
    if (!nearest(w, q, &bits) || (cut && (!nearest(w + 1, q, &above) || above != bits))) {
        long long behind = 0;
        for (U k = first, after = 0; k < end; k++) { behind += after; after |= p[k] == '.'; }
        bits = nearest_slowly(p + first, end - first, exponent - behind);
    }
done:
    bits |= negative << 63;
    __builtin_memcpy(out, &bits, 8);
    return 1;
}
