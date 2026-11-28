"""Exact cross-checks for the paired-arc torus construction (CPython stdlib)."""

from fractions import Fraction as Q
from itertools import combinations_with_replacement, product


HALF = Q(1, 2)
QUARTER = Q(1, 4)
THIRD = Q(1, 3)


def low_width(s, t):
    return min(HALF, HALF - s / 3 + s * t)


def high_width(s, v, ramp=True):
    ceiling = min(HALF, 2 * s / 3 - 2 * s * v)
    return min(ceiling, s / 3 + 2 * s * v) if ramp else ceiling


def cells(s, ramp=True):
    """Closed trapezoids whose interiors tile the block up to null boundaries."""
    low_knots = (Q(0), THIRD, HALF)
    high_knots = (Q(0), 1 / (4 * s) - Q(1, 6), THIRD - 1 / (4 * s), THIRD)
    if not ramp:
        high_knots = (Q(0), high_knots[2], THIRD)

    polygons = []
    for left, right in zip(low_knots, low_knots[1:]):
        polygons.append(
            cell(left, right, Q(0), low_width(s, left) / 2, low_width(s, right) / 2)
        )
    for left, right in zip(high_knots, high_knots[1:]):
        if left == right:
            continue
        for center in (-QUARTER, QUARTER):
            polygons.append(
                cell(
                    HALF + left,
                    HALF + right,
                    center,
                    high_width(s, left, ramp) / 4,
                    high_width(s, right, ramp) / 4,
                )
            )
    return polygons


def cell(left, right, center, left_radius, right_radius):
    return (
        (left, center - left_radius),
        (right, center - right_radius),
        (right, center + right_radius),
        (left, center + left_radius),
    )


def polygon_area(poly):
    return sum(x * v - y * u for (x, y), (u, v) in zip(poly, poly[1:] + poly[:1])) / 2


def turn(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def hull(points):
    """Return the counterclockwise convex hull by monotone chains."""
    p = sorted(set(points))
    lower = []
    for v in p:
        while len(lower) >= 2 and turn(lower[-2], lower[-1], v) <= 0:
            lower.pop()
        lower.append(v)
    upper = []
    for v in reversed(p):
        while len(upper) >= 2 and turn(upper[-2], upper[-1], v) <= 0:
            upper.pop()
        upper.append(v)
    return lower[:-1] + upper[:-1]


def upward_counts(polygons):
    checked = contacts = violations = 0
    upward_carries = [(-1, k) for k in range(-2, 3)]
    for first, last in combinations_with_replacement(polygons, 2):
        for middle in polygons:
            # Linear image of the product of three convex polygons. The image
            # equals the convex hull of the images of all vertex combinations.
            difference = hull(
                (tx + tz - 2 * ty, ux + uz - 2 * uy)
                for (tx, ux), (ty, uy), (tz, uz) in product(first, middle, last)
            )
            assert len(difference) >= 3 and polygon_area(difference) > 0
            for carry in upward_carries:
                sides = [turn(p, q, carry) for p, q in zip(difference, difference[1:] + difference[:1])]
                checked += 1
                if min(sides) > 0:
                    violations += 1
                elif min(sides) == 0:
                    contacts += 1
    return checked, contacts, violations


def branch(s, t, u, gap=Q(0), ramp=True):
    """Return the arc sign, zero for the low band, or None outside."""
    if 0 < t < HALF - gap and abs(u) < low_width(s, t) / 2:
        return 0
    if HALF < t < HALF + THIRD:
        for sign in (-1, 1):
            if abs(u - sign * QUARTER) < high_width(s, t - HALF, ramp) / 4:
                return sign
    return None


def grid_energy(s, q):
    # Use actual signed and unsigned coordinate representatives. The integers
    # below are 16*q*q times the energy or squared endpoint distance.
    gap = Q(1, 24)
    points = {}
    for t in range(q):
        for u in range(-(q // 2), (q + 1) // 2):
            sign = branch(s, Q(t, q), Q(u, q), gap=gap)
            if sign is not None:
                energy = 16 * 3456 * t * t + 8 * (4 * u - sign * q) ** 2
                points[t, u % q] = t, u, sign, energy

    halves = [tuple(z for z in range(q) if 2 * z % q == r) for r in range(q)]
    tested = downward = split_band = high_opposite_middle = 0
    for x, z in combinations_with_replacement(points.values(), 2):
        tx, ux, sx, fx = x
        tz, uz, sz, fz = z
        distance = 16 * ((tx - tz) ** 2 + (ux - uz) ** 2)
        mids = product(halves[(tx + tz) % q], halves[(ux + uz) % q])
        for midpoint in mids:
            y = points.get(midpoint)
            if y is None:
                continue
            ty, _, sy, fy = y
            carry = tx + tz - 2 * ty
            assert carry in (0, q), (q, x, y, z)
            assert fx + fz - 2 * fy >= distance, (q, x, y, z)
            tested += 1
            downward += carry == q
            split_band += carry == 0 and bool(sx) != bool(sz)
            high_opposite_middle += carry == 0 and sx == sz and sx != 0 and sy == -sx
    return tested, downward, split_band, high_opposite_middle


def main():
    rational_cases = ((Q(6, 5), Q(71, 240)), (Q(49, 40), Q(6959, 23520)))
    for s, expected_area in rational_cases:
        shapes = cells(s)
        area = sum(map(polygon_area, shapes))
        assert area == expected_area == HALF - s / 12 - 1 / (8 * s)
        assert area > Q(7, 24)
        checked, contacts, violations = upward_counts(shapes)
        assert checked == 1440 and contacts > 0 and violations == 0
        print(f"s={s}: area {area}, {checked} carry checks, {contacts} boundary contacts")

    s = Q(6, 5)
    x = Q(2, 25), Q(19, 200)
    y = Q(4, 5), Q(117, 500)
    z = Q(13, 25), Q(373, 1000)
    assert tuple(a + c - 2 * b for a, b, c in zip(x, y, z)) == (-1, 0)
    assert all(branch(s, *p, ramp=False) is not None for p in (x, y, z))
    assert branch(s, *x) == 0 and branch(s, *y) == 1 and branch(s, *z) is None
    weakened = upward_counts(cells(s, ramp=False))[-1]
    assert weakened > 0
    print(f"No rising edge: exact witness and {weakened} interior carry hits")

    totals = [0, 0, 0, 0]
    for q in (24, 25, 47, 48):
        counts = grid_energy(s, q)
        totals = [a + b for a, b in zip(totals, counts)]
        print(f"Grid {q:2d}: {counts[0]} triples, {counts[1]} downward wraps, "
              f"{counts[2]} mixed ordinary triples, {counts[3]} opposite-arc midpoints")
    assert all(totals)
    print(f"All {totals[0]} grid triples passed the energy inequality.")


if __name__ == "__main__":
    main()
