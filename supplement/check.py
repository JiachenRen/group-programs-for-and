"""Finite controls for Runs and rereads. Requires only Python 3.9+."""
from collections import Counter
from itertools import combinations, permutations, product


def normalized():
    group = list(permutations(range(3)))
    mul = [[group.index(tuple(a[b[i]] for i in range(3)))
            for b in group] for a in group]
    inv = [row.index(0) for row in mul]

    def val(word):
        v = 0
        for u in word:
            v = mul[v][u]
        return v

    total = wrong = 0
    for word in product(range(6), repeat=6):
        a, b = word[:3], word[3:]
        v = 0
        changed = []
        for x, y in zip(a, b):
            new = mul[v][x]
            changed.append(mul[mul[v][y]][inv[new]])
            v = new
        desired = mul[val(b)][inv[val(a)]]
        assert val(changed) == desired
        wrong += val(mul[y][inv[x]] for x, y in zip(a, b)) != desired
        total += 1
    print("S3 pairs, failures without prefix conjugation", total, wrong)
    assert (total, wrong) == (46656, 29160)


def common(word, triple):
    """Brute-force all admissible cuts. Equal counts force multiples of three."""
    a = tuple(x for x in word if x in triple)
    k = len(a) // 3
    for mask in range(1 << (k - 1)):
        i = 0
        for j in range(1, k + 1):
            if j < k and not (mask >> (j - 1) & 1):
                continue
            width = j - i
            piece = a[3*i:3*j]
            if len(set(piece[::width])) != 3:
                break
            if any(piece[z] != piece[(z//width)*width] for z in range(3*width)):
                break
            i = j
        else:
            return True
    return False


def patterns(k, n=4):
    """Quotient by renaming in order of first appearance."""
    def rec(w, count):
        if len(w) == k*n:
            yield w
        else:
            for x in range(min(1 + sum(c > 0 for c in count), n)):
                if count[x] < k:
                    count[x] += 1
                    yield from rec(w + (x,), count)
                    count[x] -= 1
    return rec((), [0]*n)


def small():
    triples = list(combinations(range(4), 3))

    def mask(w):
        return sum(1 << i for i, t in enumerate(triples) if common(w, t))

    words = list(patterns(2))
    first = [mask(w) for w in words]
    last = [mask(tuple(p[j] for j in w)) for p in permutations(range(4)) for w in words]
    for label, data, expected in (
        ("2 + 2", (x & y for x in first for y in last), (264600, 110208)),
        ("3", map(mask, patterns(3)), (15400, 7806)),
    ):
        counts = Counter(bin(x).count("1") for x in data)
        result = sum(counts.values()), counts[0]
        assert result == expected
        print("Multiplicities", label, "patterns and no feasible triple", *result)
    # The second segment splits evenly. The first admits no common cut.
    assert common("abacbc", "abc") is False
    assert common("abccba", "abc") is True


def construction(r, q):
    """Visit each child in a fixed order, even outside the present block."""
    def visit(p, left, right, gaps):
        if not gaps:
            assert left == right
            yield p
            return
        delayed = []
        for j in gaps:
            for copy in range(q - 2 + (j == gaps[-1])):
                child = p + ((j, copy),)
                rem = tuple(k for k in gaps if k != j)
                if left <= j < right:
                    yield from visit(child, left, j, rem)
                    delayed.append((child, j + 1, right, rem))
                else:
                    yield from visit(child, left, right, rem)
        for args in reversed(delayed):
            yield from visit(*args)
    for c in range(q - 1):
        yield from visit(((0, c),), 1, r, tuple(range(1, r)))


def has_clique(adjacency, candidates, k):
    if k == 0:
        return True
    while len(candidates) >= k:
        x = candidates.pop()
        if has_clique(adjacency, candidates & adjacency[x], k-1):
            return True
    return False


def colors():
    from math import prod
    from collections import defaultdict
    for q, stop in [(3, 6), (4, 4), (5, 4), (6, 3)]:
        for r in range(1, stop+1):
            pos = defaultdict(list)
            for i, x in enumerate(construction(r, q)):
                pos[x].append(i)
            assert len(pos) == (q-1) * prod((q-2)*j + 1 for j in range(1, r))
            assert all(len(p) == r for p in pos.values())
            graph = defaultdict(lambda: defaultdict(set))
            pairs = 0
            for x, y in combinations(pos, 2):
                k = next(i for i in range(r) if x[i] != y[i])
                expect = set()
                if k:
                    expect = {j for j, _ in x[1:k]} | {min(x[k][0], y[k][0])}
                p, b = pos[x], pos[y]
                actual = frozenset(j for j in range(1, r)
                                   if max(p[j-1], b[j-1]) < min(p[j], b[j]))
                assert actual == expect
                if len(pos) <= 120:
                    graph[actual][x].add(y)
                    graph[actual][y].add(x)
                pairs += 1
            for adj in graph.values():
                assert not has_clique(adj, set(adj), q)
            print("q, ranks, names, pairs, graphs searched", q, r, len(pos),
                  pairs, len(graph))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    normalized()
    small()
    colors()
