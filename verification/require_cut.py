"""A real large-stock instance where at least one adaptive descent is
essential for the descriptor graph to connect the endpoints. No modified
constants. These are statements about the constructed list, not lower
bounds for arbitrary MMISR algorithms.
"""
from solver import Graph
from itertools import product

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def required(r):
    p, q = r, 1
    t = 7
    M = 2*(4*r+2)*(p+2*t)
    # The p−5 isolates fill all but one of the needed p−4 relay slots.
    n = M + 12 + p-5
    leaves = range(M)
    blockers = range(M,M+6)
    tokens = range(M+6,M+12)
    idle = range(M+12,n)
    mask = lambda verts: sum(1 << i for i in verts)
    wall = mask(blockers)
    adj = [0]*n
    for pairs in (product(blockers,leaves),zip(blockers,tokens)):
        for a,b in pairs:
            adj[a] |= 1 << b
            adj[b] |= 1 << a
    bags = ([wall]+[wall | 1<<i for i in leaves]
            +[(1<<a)|(1<<b) for a,b in zip(blockers,tokens)]+[1<<i for i in idle])
    g = Graph(adj,bags,[-1]+[0]*(len(bags)-1))
    I = wall | mask(idle)
    J = mask(range(p))
    assert g.t == t and I.bit_count() == p+1 and J.bit_count() == p
    # True OPT=p: swap blockers individually to private tokens at cost
    # one, insert the target leaves, and remove everything else.
    curr = I
    for a,b in zip(blockers,tokens):
        for x in (a,b):
            curr ^= 1<<x
            assert g.independent(curr) and curr.bit_count() >= p
    assert g.independent(curr|J)
    assert (g.V & ~(g.neighbors(I)|g.neighbors(J))) == mask(idle)
    deck = g.deck(p,r)
    free = [d for d in deck if d[0] == "bank"]
    cuts = [d for d in deck if d[0] == "cut"]
    # All stock banks use leaves only; any nonempty choice of at least
    # two blockers excludes all leaves and takes the list to a small cut.
    assert g.stats["stock"] == 1 and g.stats["descents"] == 57
    assert len(free) == 2*r+1 and len(cuts) == 57
    start, end = ("bank",0,I), ("bank",0,J)
    assert all(d[2] & ~mask(leaves) == 0 for d in free)
    assert all(g.link(start,d,p,q) is None for d in free+[end])
    # The pivot tree, rather than an unknown TAR witness, must supply
    # the intermediate cut. Replay the actual returned path one edit at a time.
    path = g.threshold(I,J,p,r)
    assert path and path[0] == I and path[-1] == J
    assert all(g.independent(x) for x in path)
    assert all((x^y).bit_count() == 1 for x,y in zip(path,path[1:]))
    floor = min(z.bit_count() for z in path)
    assert floor >= p-4*q
    print(f"r={r} n={n} cut={len(cuts)} banks={len(free)} optimal={p} witness={floor} edits={len(path)-1}")


if __name__ == "__main__":
    for r in (5,8):
        required(r)
    print("PASS")
