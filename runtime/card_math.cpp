// sin, cos, exp, ln and pow for a graphics card, which has none of them. codegen/card.py links those that a program uses.
//
// The results are at most one or two places in the last digit away from the exact ones, as those of a C library are, but the two
// need not be the same. A number that has to be known better than one variable can hold is a pair: `high + low`.
typedef unsigned long long U;

template <class T> struct Is;
template <> struct Is<double> {
    static constexpr double pi2[3] = {0x1.921fb54442d18p+0, 0x1.1a62633145c07p-54, -0x1.f1976b7ed8fbcp-110};  // pi / 2
    static constexpr double ln2[3] = {0x1.62e42fefa39efp-1, 0x1.abc9e3b39803fp-56, 0x1.7b57a079a1934p-111};
    static constexpr int sin = 8, cos = 8, exp = 13, ln = 11;  // how many parts of a sum matter
    static constexpr double far = 0x1p40, most = 710, least = -746;
};
template <> struct Is<float> {
    static constexpr float pi2[3] = {0x1.921fb6p+0f, -0x1.777a5cp-25f, -0x1.ee59dap-50f};
    static constexpr float ln2[3] = {0x1.62e430p-1f, -0x1.05c610p-29f, -0x1.950d88p-54f};
    static constexpr int sin = 4, cos = 5, exp = 7, ln = 5;
    static constexpr float far = 0x1p16f, most = 89, least = -104;
};

// 2 / pi: 64 zeros, then its first 1280 bits
static constexpr U TWO_BY_PI[] = {0, 0xa2f9836e4e441529, 0xfc2757d1f534ddc0, 0xdb6295993c439041, 0xfe5163abdebbc561, 0xb7246e3a424dd2e0, 0x06492eea09d1921c,
    0xfe1deb1cb129a73e, 0xe88235f52ebb4484, 0xe99c7026b45f7e41, 0x3991d639835339f4, 0x9c845f8bbdf9283b, 0x1ff897ffde05980f, 0xef2f118b5a0a6d1f,
    0x6d367ecf27cb09b7, 0x4f463f669e5fea2d, 0x7527bac7ebe5f17b, 0x3d0739f78a5292ea, 0x6bfb5fb11f8d5d08, 0x56033046fc7b6bab, 0xf0cfbc209af4361d};

static constexpr double ONE_BY_FACTORIAL[] = {1, 1, 1 / 2.0, 1 / 6.0, 1 / 24.0, 1 / 120.0, 1 / 720.0, 1 / 5040.0, 1 / 40320.0, 1 / 362880.0, 1 / 3628800.0, 1 / 39916800.0,
    1 / 479001600.0, 1 / 6227020800.0, 1 / 87178291200.0, 1 / 1307674368000.0, 1 / 20922789888000.0, 1 / 355687428096000.0, 1 / 6402373705728000.0};

template <class T> struct Pair { T high, low; };

static double fma(double a, double b, double c) { return __builtin_fma(a, b, c); }
static float fma(float a, float b, float c) { return __builtin_fmaf(a, b, c); }
static double whole(double x) { return __builtin_rint(x); }
static float whole(float x) { return __builtin_rintf(x); }
static double size(double x) { return __builtin_fabs(x); }
static float size(float x) { return __builtin_fabsf(x); }

template <class T> static Pair<T> sum(T a, T b) {
    T s = a + b, other = s - a;
    return {s, (a - (s - other)) + (b - other)};
}
template <class T> static Pair<T> product(T a, T b) {
    T p = a * b;
    return {p, fma(a, b, -p)};
}
template <class T> static Pair<T> sum(Pair<T> a, Pair<T> b) {
    Pair<T> s = sum(a.high, b.high);
    return sum(s.high, s.low + (a.low + b.low));
}
template <class T> static Pair<T> product(Pair<T> a, Pair<T> b) {
    Pair<T> p = product(a.high, b.high);
    return sum(p.high, p.low + (a.high * b.low + a.low * b.high));
}

// 2 ** n for an exponent that a normal number can have
static double power2(int n, double) { return __builtin_bit_cast(double, (U)(n + 1023) << 52); }
static float power2(int n, float) { return __builtin_bit_cast(float, (unsigned)(n + 127) << 23); }

// ---- sin and cos ----
// x = quarter * pi / 2 + rest, with the rest between -pi / 4 and pi / 4

template <class T> static Pair<T> rest_of(T x, int &quarter) {
    T n = whole(x * T(0x1.45f306dc9c883p-1));
    quarter = (int)(long long)n;
    T rest = fma(-n, Is<T>::pi2[0], x);  // exact
    Pair<T> second = product(-n, Is<T>::pi2[1]);
    Pair<T> r = sum(rest, second.high);
    return sum(r.high, r.low + (second.low - n * Is<T>::pi2[2]));
}

// A large x: only the bits of 2 / pi count that do not give whole turns.
static __attribute__((noinline)) Pair<double> rest_of_far(double x, int &quarter) {
    U bits = __builtin_bit_cast(U, x), m = (bits & ((1ull << 52) - 1)) | 1ull << 52;
    int at = (int)(bits >> 52 & 2047) - 1075 - 2 + 64, word = at >> 6, by = at & 63;
    U part[3];
    for (int i = 0; i < 3; i++)
        part[i] = by ? TWO_BY_PI[word + i] << by | TWO_BY_PI[word + i + 1] >> (64 - by) : TWO_BY_PI[word + i];
    unsigned __int128 low = (unsigned __int128)m * part[2], mid = (unsigned __int128)m * part[1] + (U)(low >> 64);
    U high = m * part[0] + (U)(mid >> 64), next = (U)mid;
    quarter = (int)(high >> 62);
    unsigned __int128 rest = ((unsigned __int128)high << 64 | next) << 2 | (U)low >> 62;
    bool below = rest >> 127;  // nearer to the next quarter
    if (below) {
        quarter++;
        rest = -rest;
    }
    int empty = (U)(rest >> 64) ? __builtin_clzll((U)(rest >> 64)) : 64;
    rest <<= empty;
    double scale = power2(-64 - empty, 0.0);
    U first = (U)(rest >> 64) & ~2047ull, then = (U)(rest >> 11);  // 53 bits, and the 64 after them
    Pair<double> part_of_quarter = {(double)first * scale, (double)then * scale * 0x1p-53};
    Pair<double> r = product(part_of_quarter, Pair<double>{Is<double>::pi2[0], Is<double>::pi2[1]});
    if (below)
        r = {-r.high, -r.low};
    if (bits >> 63) {
        r = {-r.high, -r.low};
        quarter = -quarter;
    }
    return r;
}

// c[first] - c[first + 2] * x + c[first + 4] * x ** 2 ...
template <class T> static T swinging(int first, int parts, T x) {
    T s = 0;
    for (int i = parts - 1; i >= 0; i--)
        s = fma(s, x, T(i & 1 ? -ONE_BY_FACTORIAL[first + 2 * i] : ONE_BY_FACTORIAL[first + 2 * i]));
    return s;
}
template <class T> static T sin_near(Pair<T> r) {
    T square = r.high * r.high;
    return r.high + fma(-square * r.high, swinging(3, Is<T>::sin, square), r.low * (1 - square / 2));
}
template <class T> static T cos_near(Pair<T> r) {
    T square = r.high * r.high, half = square / 2, most = 1 - half;
    return most + (((1 - most) - half) + fma(square * square, swinging(4, Is<T>::cos, square), -r.high * r.low));
}

template <class T> static T turn(T x, int ahead) {
    if (!(size(x) < __builtin_inf()))
        return x - x;
    int quarter;
    Pair<T> r;
    if (size(x) < Is<T>::far) {
        r = rest_of(x, quarter);
    } else {
        Pair<double> d = rest_of_far(x, quarter);
        r.high = (T)d.high;
        r.low = (T)(d.high - r.high + d.low);
    }
    quarter += ahead;
    T y = quarter & 1 ? cos_near(r) : sin_near(r);
    return quarter & 2 ? -y : y;
}

// ---- exp, ln and pow ----

template <class T> static T exp_of(T x, T low) {
    if (x != x)
        return x;
    if (x > Is<T>::most)
        return (T)__builtin_inf();
    if (x < Is<T>::least)
        return 0;
    T n = whole(x * T(0x1.71547652b82fep+0)), r = fma(-n, Is<T>::ln2[0], x);  // exact
    Pair<T> rest = sum(r, fma(-n, Is<T>::ln2[1], low));
    T s = 0;
    for (int i = Is<T>::exp; i >= 2; i--)
        s = fma(s, rest.high, T(ONE_BY_FACTORIAL[i]));
    T y = 1 + (rest.high + fma(rest.high * rest.high, s, rest.low));
    int half = (int)n / 2;  // in two steps: 2 ** n itself may be too large or too small
    return y * power2(half, T()) * power2((int)n - half, T());
}

// x = m * 2 ** n, m between sqrt(1/2) and sqrt(2)
static double split(double x, double &n) {
    n = 0;
    if (x < 0x1p-1022) {
        x *= 0x1p54;
        n = -54;
    }
    U bits = __builtin_bit_cast(U, x) - 0x3fe6a09e667f3bcd;  // sqrt(1/2)
    n += (int)((long long)bits >> 52);
    return __builtin_bit_cast(double, (bits & ((1ull << 52) - 1)) + 0x3fe6a09e667f3bcd);
}
static float split(float x, float &n) {
    n = 0;
    if (x < 0x1p-126f) {
        x *= 0x1p25f;
        n = -25;
    }
    unsigned bits = __builtin_bit_cast(unsigned, x) - 0x3f3504f3;
    n += (int)bits >> 23;
    return __builtin_bit_cast(float, (bits & 0x7fffff) + 0x3f3504f3);
}

// ln(m) = 2 * q + 2/3 * q ** 3 + 2/5 * q ** 5 ... for q = (m - 1) / (m + 1); here what follows `first`, divided by q ** (first - 2)
template <class T> static T ln_parts(int first, T square) {
    T s = 0;
    for (int i = 2 * Is<T>::ln + 1; i >= first; i -= 2)
        s = fma(s, square, T(2.0 / i));
    return s * square;
}

template <class T> static T ln(T x) {
    if (!(x > 0))
        return x == 0 ? -(T)__builtin_inf() : (T)__builtin_nan("");
    if (x == (T)__builtin_inf())
        return x;
    T n, f = split(x, n) - 1, q = f / (2 + f), half = f * f / 2;
    Pair<T> twos = product(n, Is<T>::ln2[0]);
    T small = fma(q, half + ln_parts(3, q * q), fma(n, Is<T>::ln2[1], twos.low));
    return twos.high - ((half - small) - f);
}

// The same, as a pair.
template <class T> static Pair<T> ln_pair(T x) {
    T n, m = split(x, n), f = m - 1, g = m + 1, below = m - (g - 1), s = f / g;
    Pair<T> q = sum(s, (fma(-s, g, f) - s * below) / g), square = product(q, q);
    T third = T(2.0 / 3);
    Pair<T> inner = sum(Pair<T>{third, fma(T(-3), third, T(2)) / 3}, Pair<T>{ln_parts(5, square.high), 0});
    Pair<T> y = sum(Pair<T>{2 * q.high, 2 * q.low}, product(product(q, square), inner));
    Pair<T> twos = product(n, Is<T>::ln2[0]);
    twos.low += n * Is<T>::ln2[1];
    return sum(sum(twos.high, twos.low), y);
}
template <class T> static T pow(T x, T y) {
    const T inf = (T)__builtin_inf(), half = y / 2, a = size(x);
    if (y == 0 || x == 1)
        return 1;
    if (x != x || y != y)
        return x + y;
    bool even = whole(half) == half, integer = whole(y) == y, odd = integer && !even;
    T sign = odd && __builtin_signbit(x) ? -1 : 1;
    if (a == 0 || a == inf)
        return (a == 0) == (y > 0) ? sign * 0 : sign * inf;
    if (size(y) == inf)
        return a == 1 ? 1 : (a > 1) == (y > 0) ? inf : 0;
    if (x < 0 && !integer)
        return (T)__builtin_nan("");
    Pair<T> l = ln_pair(a), p = product(y, l.high);
    if (size(p.high) > 1200)
        return p.high > 0 ? sign * inf : sign * 0;
    return sign * exp_of(p.high, p.low + y * l.low);
}

#define FOR(T, F)                                                 \
    extern "C" T card_sin_##F(T x) { return x == 0 ? x : turn(x, 0); } \
    extern "C" T card_cos_##F(T x) { return turn(x, 1); }         \
    extern "C" T card_exp_##F(T x) { return exp_of(x, T(0)); }    \
    extern "C" T card_log_##F(T x) { return ln(x); }              \
    extern "C" T card_pow_##F(T x, T y) { return pow(x, y); }
FOR(double, f64)
FOR(float, f32)
