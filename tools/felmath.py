"""Exact bounds for the math words FEL links to (written by Claude).

Each function takes the bounds of its argument as Fractions and returns bounds that are guaranteed to
contain the true value: series are cut off with a proven remainder and rounded outward. A value comes out
exact (low == high) only when it is exactly rational, such as the square root of 9 or the exponential of 0,
so "is" claims hold only when they are true and inequalities hold whenever the bounds separate.
No floating point is used anywhere.
"""
from fractions import Fraction
from math import isqrt

DIGITS = 40
SCALE = 10 ** DIGITS
LIMIT = 1000  # arguments beyond this are left unbounded rather than computed slowly


def down(x):
    return Fraction((x.numerator * SCALE) // x.denominator, SCALE)


def up(x):
    return -down(-x)


def outward(low, high):
    return down(low), up(high)


def sqrt_bounds(x):
    if x < 0:
        return None
    n, d = x.numerator, x.denominator
    rn, rd = isqrt(n), isqrt(d)
    if rn * rn == n and rd * rd == d:
        exact = Fraction(rn, rd)
        return exact, exact
    scaled = x * SCALE * SCALE
    low = isqrt(scaled.numerator // scaled.denominator)
    return Fraction(low, SCALE), Fraction(low + 1, SCALE)


def exp_point(x):
    """Bounds on e**x for a rational x."""
    if x == 0:
        return Fraction(1), Fraction(1)
    if x < 0:
        low, high = exp_point(-x)
        return outward(1 / high, 1 / low)
    halvings = 0
    while x > Fraction(1, 2):
        x /= 2
        halvings += 1
    total, term, n = Fraction(1), Fraction(1), 0
    while True:
        n += 1
        term = term * x / n
        total += term
        # For 0 < x <= 1/2 the tail after this term is below term * x / (n + 1) * 2.
        tail = term * x / (n + 1) * 2
        if tail < Fraction(1, SCALE * 10 ** 5):
            break
    low, high = outward(total, total + tail)
    for _ in range(halvings):
        low, high = outward(low * low, high * high)
    return low, high


def ln2():
    return atanh_sum(Fraction(1, 3), 2)


def atanh_sum(z, factor):
    """Bounds on factor * atanh(z) for 0 <= z <= 1/3, which is log((1 + z) / (1 - z)) when factor is 2."""
    total, power, k = Fraction(0), z, 0
    while True:
        total += power / (2 * k + 1)
        power *= z * z
        k += 1
        tail = power / (2 * k + 1) / (1 - z * z)
        if tail < Fraction(1, SCALE * 10 ** 5):
            break
    return outward(factor * total, factor * (total + tail))


def log_point(x):
    if x <= 0:
        return None
    if x == 1:
        return Fraction(0), Fraction(0)
    if x < 1:
        low, high = log_point(1 / x)
        return -high, -low
    k = 0
    while x > Fraction(4, 3):
        x /= 2
        k += 1
    low, high = atanh_sum((x - 1) / (x + 1), 2)
    two_low, two_high = ln2()
    return outward(low + k * two_low, high + k * two_high)


def trig_point(x, start):
    """Bounds on sin x (start 1) or cos x (start 0) by the alternating Taylor series."""
    if x == 0:
        value = Fraction(start ^ 1)
        return value, value
    total, term, n = Fraction(0), Fraction(1), 0
    if start == 1:
        term, n = x, 1
    sign = 1
    while True:
        total += sign * term
        term = term * x * x / ((n + 1) * (n + 2))
        n += 2
        sign = -sign
        if abs(term) < Fraction(1, SCALE * 10 ** 5) and n > abs(x):
            break
    # Past n > |x| the terms shrink and alternate, so the error is at most the first omitted term.
    return outward(total - abs(term), total + abs(term))


def pi_bounds():
    """Machin: pi = 16 atan(1/5) - 4 atan(1/239)."""
    def atan_inverse(m):
        total, power, k = Fraction(0), Fraction(1, m), 0
        while power > Fraction(1, SCALE * 10 ** 5):
            total += (-1) ** k * power / (2 * k + 1)
            power /= m * m
            k += 1
        return total - power, total + power
    a_low, a_high = atan_inverse(5)
    b_low, b_high = atan_inverse(239)
    return outward(16 * a_low - 4 * b_high, 16 * a_high - 4 * b_low)


def monotone(point, low, high):
    a, b = point(low), point(high)
    if a is None or b is None:
        return None
    return a[0], b[1]


def bounds(link, args):
    """Bounds on the linked function at the argument bounds, or None if they cannot be computed."""
    if link == "Real.pi" and not args:
        return pi_bounds()
    if len(args) != 1:
        return None
    low, high = args[0]
    if low is None or high is None or max(abs(low), abs(high)) > LIMIT:
        return None
    if link == "Real.sqrt":
        return monotone(sqrt_bounds, low, high) if low >= 0 else None
    if link == "Real.exp":
        return monotone(exp_point, low, high)
    if link == "Real.log":
        return monotone(log_point, low, high) if low > 0 else None
    if link == "abs":
        if low >= 0:
            return low, high
        if high <= 0:
            return -high, -low
        return Fraction(0), max(-low, high)
    if link in ("Real.sin", "Real.cos", "Real.tan") and low == high:
        if link == "Real.tan":
            s, c = trig_point(low, 1), trig_point(low, 0)
            if c[0] <= 0 <= c[1]:
                return None
            corners = [a / b for a in s for b in c]
            return outward(min(corners), max(corners))
        return trig_point(low, 1 if link == "Real.sin" else 0)
    return None


FUNCTIONS = {"Real.sqrt", "Real.exp", "Real.log", "Real.sin", "Real.cos", "Real.tan", "abs", "Real.pi"}
