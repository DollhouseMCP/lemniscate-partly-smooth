#!/usr/bin/env python3
"""Exact dyadic minor controls and a rational certificate for the scalar margins."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import permutations, product
from math import ceil, comb, isqrt, lcm, prod


@dataclass(frozen=True)
class Gaussian:
    """An element of Q(i) in the basis 1, i."""

    re: Q = Q(0)
    im: Q = Q(0)

    def __add__(self, other):
        return Gaussian(self.re + other.re, self.im + other.im)

    def __neg__(self):
        return Gaussian(-self.re, -self.im)

    def __mul__(self, other):
        return Gaussian(
            self.re * other.re - self.im * other.im,
            self.re * other.im + self.im * other.re,
        )

    def __pow__(self, exponent):
        result = ONE
        factor = self
        while exponent:
            if exponent % 2:
                result *= factor
            factor *= factor
            exponent //= 2
        return result

    def divided_by_integer(self, divisor):
        return Gaussian(Q(self.re, divisor), Q(self.im, divisor))

    def divisible_by(self, divisor):
        quotient = self.divided_by_integer(divisor)
        return quotient.re.denominator == quotient.im.denominator == 1

    def __str__(self):
        return f"({self.re}, {self.im})"


ZERO = Gaussian()
ONE = Gaussian(Q(1))
I = Gaussian(im=Q(1))
GRID = (ZERO, ONE, I, ONE + I)


def multiply_polynomials(left, right, size):
    result = [ZERO] * min(size, len(left) + len(right) - 1)
    for i, a in enumerate(left[:size]):
        for j, b in enumerate(right[: size - i]):
            result[i + j] = result[i + j] + a * b
    return result


def coefficient(factors, degree):
    """Compute a coefficient of a product of polynomial powers."""
    result = [ONE]
    for polynomial, exponent in factors:
        for _ in range(exponent):
            result = multiply_polynomials(result, polynomial, degree + 1)
    return result[degree] if degree < len(result) else ZERO


def formal_chart(size):
    """Solve x = x^3 - t^2 and (3x^2 - 1)V = 1 coefficient by coefficient."""
    x = [ZERO] * size
    for d in range(1, size):
        x[d] = coefficient([(x, 3)], d) + Gaussian(Q(-int(d == 2)))
    square = multiply_polynomials(x, x, size)
    v = [-ONE] + [ZERO] * (size - 1)
    for d in range(1, size):
        v[d] = Gaussian(Q(3)) * sum(
            (square[k] * v[d - k] for k in range(1, d + 1)), ZERO
        )
    for d in range(size):
        cubic = coefficient([(x, 3)], d)
        assert cubic + -x[d] == Gaussian(Q(int(d == 2)))
        j = [Gaussian(Q(3)) * term for term in square]
        j[0] = j[0] + -ONE
        assert coefficient([(j, 1), (v, 1)], d) == (ONE if d == 0 else ZERO)
    assert all(term.divisible_by(1) for term in x + v)
    return x, v


@dataclass(frozen=True)
class Minor:
    cutoff: int
    pole_weight: Q
    jet_weight: Q
    theta: Q
    weights: tuple[int, ...]
    numerators: tuple[int, ...]
    cofactors: tuple[int, ...]
    dyadic_powers: tuple[int, ...]
    rows: tuple
    columns: tuple

    def __post_init__(self):
        assert len(self.rows) == len(self.columns)
        assert len(set(self.rows)) == len(set(self.columns)) == len(self.rows)
        for j, k, beta in self.rows:
            assert 0 <= j < len(GRID)
            assert self.jet_weight * k + self.weight(beta) / self.theta < self.cutoff
        assert all(column in self.source_columns() for column in self.columns)

    def weight(self, alpha):
        return sum(w * a for w, a in zip(self.weights, alpha, strict=True))

    def source_columns(self):
        limits = tuple(self.cutoff // w for w in self.weights)
        pole_limit = self.cutoff // self.pole_weight
        return tuple(
            (a, b, alpha)
            for a in range(pole_limit // 2 + 1)
            for b in (0, 1)
            for alpha in product(*(range(limit + 1) for limit in limits))
            if self.pole_weight * (2 * a + 3 * b) + self.weight(alpha) <= self.cutoff
        )

    def matrices(self):
        limits = tuple(self.cutoff // w for w in self.weights)
        u = tuple(ceil(w / (self.theta * self.jet_weight)) for w in self.weights)
        l = tuple(lcm(*range(1, cutoff + 1)) for cutoff in u)
        q = tuple(c * 2**n for c, n in zip(self.cofactors, self.dyadic_powers, strict=True))
        size = ceil(self.cutoff / self.jet_weight)
        x, v = formal_chart(max(size, *u))
        x = x[:size]
        logs = [[ZERO] + [v[d - 1].divided_by_integer(d) for d in range(1, end + 1)] for end in u]
        cleared_logs = [[Gaussian(Q(li)) * term for term in ell] for li, ell in zip(l, logs)]
        assert all(term.divisible_by(1) for ell in cleared_logs for term in ell)
        clearing_factor = prod(li**h for li, h in zip(l, limits))
        tags = tuple((j, a, b, tau) for j in range(len(GRID)) for a, b, tau in self.source_columns())
        t = [ZERO, ONE]

        def direct(row, column):
            j, k, beta = row
            a, b, alpha = column
            if any(bi > ai for bi, ai in zip(beta, alpha)):
                return ZERO
            factors = [(x, a), (t, b)]
            scale = Q(clearing_factor)
            for pi, qi, ai, bi, ell in zip(self.numerators, q, alpha, beta, logs):
                center = (GRID[j] * Gaussian(Q(pi))).divided_by_integer(qi)
                factors.append(([center, *ell[1:]], ai - bi))
                scale *= comb(ai, bi) * Q(qi) ** (ai - bi)
            return Gaussian(scale) * coefficient(factors, k)

        def row_scalar(row, tag):
            j, k, beta = row
            center_index, a, b, tau = tag
            if j != center_index or any(bi > ti for bi, ti in zip(beta, tau)):
                return ZERO
            scale = 1
            factors = [(x, a), (t, b)]
            for qi, li, bi, ti, ell in zip(q, l, beta, tau, cleared_logs):
                scale *= qi ** (ti - bi) * li**bi * comb(ti, bi)
                factors.append((ell, ti - bi))
            integral_coefficient = coefficient(factors, k)
            assert integral_coefficient.divisible_by(1)
            return Gaussian(Q(scale)) * integral_coefficient

        def column_vector(tag, column):
            j, a, b, tau = tag
            column_a, column_b, alpha = column
            if (a, b) != (column_a, column_b) or any(ti > ai for ti, ai in zip(tau, alpha)):
                return ZERO
            result = ONE
            for li, h, pi, ti, ai in zip(l, limits, self.numerators, tau, alpha):
                result *= Gaussian(Q(li ** (h - ti) * comb(ai, ti)))
                result *= (GRID[j] * Gaussian(Q(pi))) ** (ai - ti)
            return result

        vectors = [tuple(column_vector(tag, col) for col in self.columns) for tag in tags]
        m_direct = tuple(tuple(direct(row, col) for col in self.columns) for row in self.rows)
        m_tagged = []
        for row in self.rows:
            scalars = [row_scalar(row, tag) for tag in tags]
            m_tagged.append(tuple(
                sum((scalar * vector[c] for scalar, vector in zip(scalars, vectors)), ZERO)
                for c in range(len(self.columns))
            ))
        return m_direct, tuple(m_tagged), l

    def minimum_supported_exponent(self):
        # Restrict to labels whose column vector has a possible nonzero entry.
        supported = tuple(
            (a, b, tau)
            for a, b, tau in self.source_columns()
            if any(
                (a, b) == (ca, cb) and all(ti <= ai for ti, ai in zip(tau, alpha))
                for ca, cb, alpha in self.columns
            )
        )
        options = [
            [(j, a, b, tau) for a, b, tau in supported if all(bi <= ti for bi, ti in zip(beta, tau))]
            for j, _, beta in self.rows
        ]
        return min(
            sum(
                n * (ti - bi)
                for (_, _, _, tau), (_, _, beta) in zip(labels, self.rows)
                for n, ti, bi in zip(self.dyadic_powers, tau, beta)
            )
            for labels in product(*options)
            if len(set(labels)) == len(labels)
        )


def determinant(matrix):
    result = ZERO
    for indices in permutations(range(len(matrix))):
        inversions = sum(i > j for k, i in enumerate(indices) for j in indices[k + 1 :])
        term = prod((row[c] for row, c in zip(matrix, indices)), start=ONE)
        result += -term if inversions % 2 else term
    return result


def verify_minors():
    m5 = Minor(
        40, Q(1), Q(5, 2), Q(2, 5), (5, 6), (5, 11), (17, 25), (2, 3),
        ((1, 0, (0, 0)), (1, 2, (1, 0)), (2, 1, (0, 1)), (3, 5, (0, 0)), (0, 2, (0, 0))),
        ((0, 0, (1, 1)), (1, 0, (2, 0)), (0, 1, (0, 2)), (0, 0, (2, 1)), (0, 0, (2, 2))),
    )
    direct, tagged, l = m5.matrices()
    assert direct == tagged and all(value.divisible_by(1) for row in direct for value in row)
    assert all(li % 2 == 0 for li in l)
    assert determinant(direct) != ZERO
    print(f"PASS 5×5 exact identity in Z[i], with even L_i = {l}")

    for size, grid_index, expected_exponent in ((2, 1, 2), (3, 3, 6)):
        fixture = Minor(
            19, Q(10), Q(9), Q(1, 5), (2,), (5,), (1,), (2,),
            tuple((grid_index, k, (0,)) for k in range(size)),
            tuple((0, 0, (a,)) for a in range(1, size + 1)),
        )
        direct, tagged, _ = fixture.matrices()
        exponent = fixture.minimum_supported_exponent()
        det = determinant(direct)
        assert direct == tagged and exponent == expected_exponent
        assert det != ZERO and det.divisible_by(2**exponent)
        if size == 3:
            assert det.im != 0
        print(f"PASS {size}×{size} forced collision, det = {det}, 2^{exponent} divides det")

    negative = Minor(
        21, Q(3), Q(10), Q(1, 5), (2,), (3,), (1,), (2,),
        ((1, 0, (0,)), (1, 2, (0,))),
        ((0, 0, (1,)), (1, 0, (1,))),
    )
    direct, tagged, l = negative.matrices()
    det = determinant(direct)
    assert direct == tagged and l == (1,)
    assert negative.minimum_supported_exponent() == 0
    assert det == Gaussian(Q(-9)) and not det.divisible_by(2)
    print(f"PASS distinct (a,b) negative control: det = {det} is odd")


def verify_margins(delta):
    """Certify finite scalar margins by rational inequalities and simplex volumes."""
    nu = Q(3, 2)
    u = 1 - delta
    theta, a, b, c = Q(4, 5), Q(223, 250), Q(3573, 4000), Q(559, 500)
    eta = Q(1, 1000)
    m = 24_000
    c_lcm_upper, c0_upper, cw_upper = 6, 256, 256
    # (6.1)-(6.2), using the effective exponent in the parameter gap.
    assert 0 <= delta < 1 and nu > 1 + delta
    assert 0 < theta < a < b < 1 and 1 < c and b < 1 / c and b < c * theta < 1
    assert 0 < eta < 1
    gap = (nu + u) * (a * (1 - eta) - theta) - (1 - theta)
    assert gap > 0
    epsilon = min(1, gap) / 4

    # (6.3)-(6.4): floor(sqrt(x)) = isqrt(floor(x)) for x >= 0.
    c_to_m = c**m
    n = isqrt(c_to_m.numerator // c_to_m.denominator)
    k = n**2
    w0 = 1 / b**m
    theta_to_m = theta**m
    v0 = 4 * k * theta_to_m * w0
    assert n >= 1 and k <= c_to_m
    assert k * theta_to_m < 1 and k * w0 * theta_to_m / v0 == Q(1, 4)

    # (6.5), with log 2 < 1 and kappa = log(2)/4 > 1/8.
    initial_cost = (c_lcm_upper * m / theta + 1) / v0 + c0_upper * k / w0
    collision_limit_lower = eta**2 * (b / a) ** m / (32 * (m + 1))
    cheap_limit = 4 * (m + 1) * k * a**m
    assert initial_cost < epsilon
    assert collision_limit_lower > 8 and 4 * cheap_limit < eta

    # (6.6) is the contradiction hypothesis. Its successive EPA choices
    # can be taken above this common lower bound. No approximants are needed
    # for the numerical comparison, and the bounds hold for any such weights.
    weight_numerator = c_lcm_upper * m + theta + u + nu + (cw_upper * k).bit_length()
    wmin = max(1, ceil(4 * weight_numerator / epsilon))
    weight_cost = weight_numerator / wmin
    cost = initial_cost + weight_cost
    assert weight_cost < epsilon and cost < 2 * epsilon  # (6.7)-(6.8)

    # A concrete test scale w_i = wmin * 2^i (0 <= i < m). The same certificate
    # works for arbitrary larger/EPA-separated weights on substituting a
    # bound for sum(w_i/ theta). H can be increased to a cofinal cutoff.
    weight_sum_upper = wmin << m
    size = ceil(max(1, w0, v0 + weight_sum_upper / theta, weight_sum_upper / a))
    # For H >= 2(m+1)*size each simplex count is between its volume and
    # twice its volume. The factor 2 follows from
    # (1+1/(2d))^d <= sum_{j=0}^d 2^{-j} < 2 for dimension d.
    first_cutoff = max(2 * (m + 1) * size, 2 * c0_upper * k)
    cutoff_power = first_cutoff.bit_length()
    while True:
        h = 1 << cutoff_power
        # For w_i, v0, w_i/theta >= 1, M_H <= K(1+H)^(m+1)
        # and T_H <= (1+H)^m. Also kappa-log(1-2^(-1/2)) < 3.
        remainder = Q(c0_upper * k + k.bit_length() + (2 * m + 1) * (cutoff_power + 1) + 3, h)
        if remainder < epsilon:
            break
        cutoff_power += 1
    assert min(wmin, v0) >= 1

    # (6.9)-(6.11): bound the inputs to both determinant comparisons.
    # From the volume bounds, c_H >= c_infty / 2 and the label
    # ratio is <= 4 times its limit (the floor factor costs <= 2).
    assert cost + remainder < gap
    assert 1 + cost + remainder < collision_limit_lower / 2
    assert 4 * cheap_limit < eta
    assert (nu + u) * (a * (1 - eta)) - 1 - (nu + u - 1) * theta == gap
    print(
        f"PASS §6 scalar margins: δ={delta}, ν={nu}, m={m}, w_min={wmin}, H=2^{cutoff_power}; "
        f"G_eff={gap}, cost upper bound ≈ {float(cost + remainder):.3g}, "
        f"c_H lower bound ≈ {float(collision_limit_lower / 2):.3g}, "
        f"cheap ratio upper bound ≈ {float(4 * cheap_limit):.3g}"
    )


if __name__ == "__main__":
    verify_minors()
    verify_margins(Q(0))
    verify_margins(Q(1, 4))
