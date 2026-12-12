"""Sharp ratios for the specific deterministic order in solver.py.

Full all-target solve for the first three instances. For q = 2 the number
of branches is already large; check the two explicit links, not a full
solve. Nothing here is a lower bound for other algorithms or tie rules.
"""
from itertools import product
from solver import Graph

if not __debug__:
    raise SystemExit("Enable assertions before running this test.")


def mask(vertices):
    return sum(1 << i for i in vertices)


def check(g, path, left, right):
    assert path[0] == left and path[-1] == right
    assert all(g.independent(x) for x in path)
    assert all((x^y).bit_count() == 1 for x,y in zip(path,path[1:]))
    return min(x.bit_count() for x in path)


def sharp(r,q):
    p = r*q
    c = 4*q+2
    m = p-4*q-1
    assert q >= 1 and r >= 6 and m >= q
    t = c+1
    M = 2*(4*r+2)*(p+2*t)
    n = M+2*c+2*m
    leaves = range(M)
    centers = range(M,M+c)
    private = range(M+c,M+2*c)
    X = mask(centers)
    adj = [0]*n

    def add(edges):
        for i,j in edges:
            adj[i] |= 1 << j
            adj[j] |= 1 << i

    add(product(centers,leaves))
    add(zip(centers,private))
    bags = ([X] + [X | (1<<i) for i in leaves]
            + [(1<<u)|(1<<v) for u,v in zip(centers,private)])
    low = high = 0
    for i in range(0,m,q):
        count = min(q,m-i)
        a = M+2*c+2*i
        L = range(a,a+count)
        H = range(a+count,a+2*count)
        add(product(L,H))
        bags.append(mask(L) | mask(H))
        low |= mask(L)
        high |= mask(H)
    g = Graph(adj,bags,[-1]+[0]*(len(bags)-1))
    I, J = X | high, mask(range(p))
    assert g.t == t and I.bit_count() == p+1 and J.bit_count() == p
    # The real optimum is p: remove each blocker and replace it with
    # its token; then insert all of J and remove everything else.
    curr = I
    for a,b in zip(centers,private):
        for x in (a,b):
            curr ^= 1 << x
            assert g.independent(curr) and curr.bit_count() >= p
    assert g.independent(curr|J)
    # W consists of all M leaves; every root bank is a set of p leaves.
    # I interacts with them only through m allowable vertices, one short.
    assert g.split(mask(leaves),p+2*t) == X
    assert g.V & ~(g.neighbors(I)|g.neighbors(J)) == high
    src, dst = ("bank",0,I), ("bank",0,J)
    assert g.link(src,dst,p,q) is None
    A = mask(centers[:q+1])
    H = A | mask(private[q+1:]) | low
    assert g.optimum(g.V,X,A) == H
    cut = ("cut",X,H)
    left = g.link(src,cut,p,q)
    right = g.link(cut,dst,p,q)
    assert check(g,left,I,H) == p-4*q
    assert check(g,right,H,J) >= p-4*q
    if q == 1:
        opt, path = g.solve(I,J,r)
        assert g.stats["stock"] == 1 and g.stats["descents"] == 57
        assert check(g,path,I,J) == opt == p-4*q
        mode = "solve"
    else:
        path = left + right[1:]
        assert check(g,path,I,J) == p-4*q
        mode = "links"
    print(f"r={r} q={q} n={n} opt={p} witness={p-4*q} mode={mode} edits={len(path)-1}")


if __name__ == "__main__":
    for r,q in ((6,1),(8,1),(12,1),(8,2)):
        sharp(r,q)
    print("PASS")
