"""Exact small-instance checks of the midpoint-rank construction."""

from fractions import Fraction
from itertools import accumulate, combinations, product
from random import Random


def rank(rows):
    pivots = {}
    for raw in rows:
        row = list(map(Fraction, raw))
        for index in range(len(row)):
            pivot = row[index]
            if not pivot:
                continue
            if index not in pivots:
                pivots[index] = [entry / pivot for entry in row]
                break
            row = [a - pivot * b for a, b in zip(row, pivots[index])]
    return len(pivots)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def verify(weights, coefficients, capacity, rhs):
    n = len(weights)
    distinct = sorted(set(coefficients))
    groups = [
        sorted((i for i, c in enumerate(coefficients) if c == key), key=weights.__getitem__)
        for key in distinct
    ]
    costs = [
        tuple(accumulate((weights[i] for i in group), initial=0))
        for group in groups
    ]
    box = list(product(*(range(len(g) + 1) for g in groups)))
    profile_weight = lambda z: sum(cost[k] for cost, k in zip(costs, z))
    feasible = [z for z in box if profile_weight(z) <= capacity]
    profiles = [z for z in feasible if dot(distinct, z) == rhs]
    tight = []
    valid = True
    for x in product((0, 1), repeat=n):
        if dot(weights, x) <= capacity:
            level = dot(coefficients, x)
            valid &= level <= rhs
            if level == rhs:
                tight.append(x)
    assert valid == all(dot(distinct, z) <= rhs for z in feasible)

    swaps = set()
    for j, group in enumerate(groups):
        for i, k in combinations(group, 2):
            remaining = [weights[s] for s in group if s not in {i, k}]
            usable = any(
                0 < z[j] < len(group)
                and profile_weight(z) - costs[j][z[j]] + weights[k]
                + sum(remaining[:z[j] - 1]) <= capacity
                for z in profiles
            )
            assert usable == any(not x[i] and x[k] for x in tight)
            if usable:
                swaps.add((i, k))

    anchors = {}
    slices = {}
    for z in profiles:  # product order is the fixed lexicographic order.
        parity = tuple(k % 2 for k in z)
        anchors.setdefault(parity, z)
        for j, k in enumerate(z):
            slices.setdefault((parity, j, k), z)
    representatives = set(anchors.values()) | set(slices.values())

    def paired(z, a):
        for j, (x, y) in enumerate(zip(z, a)):
            middle = (x + y) // 2
            low = min(x, y)
            for k in range(middle - low):
                yield j, (groups[j][low + k], groups[j][middle + k])

    cancellations = 0
    profile_set = set(profiles)
    for z in profiles:
        parity = tuple(k % 2 for k in z)
        a = anchors[parity]
        mid = tuple((x + y) // 2 for x, y in zip(z, a))
        assert mid in profile_set
        assert z == a or mid < z
        missing = [(j, e) for j, e in paired(z, a) if e not in swaps]
        assert len(missing) <= 1
        if missing and z not in representatives:
            j, e = missing[0]
            y = slices[parity, j, z[j]]
            assert y <= z
            assert [(j, e)] == [(c, v) for c, v in paired(y, a) if v not in swaps]
            cancellations += 1

    rows = [
        (0, *(int(r == k) - int(r == i) for r in range(n)))
        for group in groups
        for i, k in zip(group, group[1:])
        if (i, k) in swaps
    ]
    for z in representatives:
        chosen = {i for group, k in zip(groups, z) for i in group[:k]}
        rows.append((1, *(int(i in chosen) for i in range(n))))
    dimension = rank(rows)
    assert dimension == rank((1, *x) for x in tight)
    return valid, dimension, cancellations


def main():
    # Two eight-item facet instances.
    examples = [
        ((99, 101, 700, 300, 500, 600, 400, 300), (1, 1, 7, 3, 5, 6, 4, 3), 1400, 14),
        ((1001, 2002, 3032, 4004, 5008, 6016, 7064, 8128), tuple(range(1, 9)), 21227, 21),
    ]
    for weights, coefficients, capacity, rhs in examples:
        valid, dimension, _ = verify(weights, coefficients, capacity, rhs)
        assert valid and dimension == len(weights)
    print("Both eight-item instances have full facet rank.")

    coefficients = (1, 1) + (2,) * 4 + (3,) * 4 + (4,) * 4
    weights = (9, 11) + tuple(10 * c for c in coefficients[2:])
    _, _, cancellations = verify(weights, coefficients, 160, 16)
    assert cancellations > 0
    print(f"A nonrepresentative needs its exceptional pair canceled ({cancellations} cases).")

    rng = Random(1127)
    for _ in range(80):
        n = rng.randint(4, 11)
        coefficients = tuple(rng.randrange(5) for _ in range(n))
        weights = tuple(rng.randint(1, 14) for _ in range(n))
        capacity = rng.randint(max(weights), sum(weights))
        rhs = rng.randint(0, sum(coefficients) + 1)
        verify(weights, coefficients, capacity, rhs)
    print("80 additional small instances agree with exhaustive rational rank.")


if __name__ == "__main__":
    main()
