"""Check the open-wedge inequality on labeled three-colorings through order five."""

from collections import Counter
from itertools import combinations, product


def verify():
    checked = 0
    for n in range(2, 6):
        pairs = list(combinations(range(n), 2))
        triples = [list(combinations(triple, 2))
                   for triple in combinations(range(n), 3)]
        for colors in product(range(3), repeat=len(pairs)):
            edge = dict(zip(pairs, colors))
            marked = {pair for pair in pairs if edge[pair] == 2}
            if any(all(pair in marked for pair in triangle) for triangle in triples):
                continue

            conflicts = Counter()
            for triangle in triples:
                if all(edge[pair] > 0 for pair in triangle):
                    marks = [pair for pair in triangle if pair in marked]
                    if len(marks) == 2:
                        conflicts.update(marks)

            m = len(marked)
            t = max(conflicts.values(), default=0)
            missing = colors.count(0)
            degrees = Counter(vertex for pair in marked for vertex in pair)
            degree_square_sum = sum(degree**2 for degree in degrees.values())
            scaled_variance = n * degree_square_sum - 4 * m**2
            assert n * degree_square_sum <= (
                n * (t + 2) * m + 8 * m * missing + 4 * scaled_variance
            )
            checked += 1
    return checked


if __name__ == "__main__":
    checked = verify()
    assert checked == 43_833
    print(f"PASS: {checked} labeled graphs without a fully marked triangle")
