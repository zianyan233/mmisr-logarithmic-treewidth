"""Independent exchange audit, including every maximizer at exact traces.
Also explicit families with sharp certificates for 0, 1 and 2 banks.
These are tests of bridge guarantees, not of the global optimal ratio.
"""
from itertools import combinations

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def sub(S):
    A = S
    while True:
        yield A
        if not A:
            return
        A = (A-1) & S


def check(n):
    V = (1 << n) - 1
    edges = list(combinations(range(n),2))
    total = ties = cross = failure = 0
    for e in range(1 << len(edges)):
        adj = [0]*n
        for k,(a,b) in enumerate(edges):
            if e >> k & 1:
                adj[a] |= 1 << b
                adj[b] |= 1 << a
        NN = [0]
        for S in range(1,V+1):
            NN.append(NN[S & (S-1)] | adj[(S & -S).bit_length()-1])
        comps = {}
        for X in range(V+1):
            left = V ^ X
            parts = []
            while left:
                C = left & -left
                while (new := left & NN[C] & ~C):
                    C |= new
                parts.append(C)
                left ^= C
            comps[X] = parts
        for R in range(V+1):
            independent = [S for S in sub(R) if not (S & NN[S])]
            alpha = max(map(int.bit_count,independent))
            for Z in range(V+1):
                buckets = {}
                for S in independent:
                    buckets.setdefault(S & Z,[]).append(S)
                for trace,candidates in buckets.items():
                    top = max(map(int.bit_count,candidates))
                    maxima = [S for S in candidates if S.bit_count() == top]
                    for X in sub(Z):
                        for C in comps[X]:
                            lower = max((C & W).bit_count() for W in candidates)
                            for D in maxima:
                                assert (C & D).bit_count() >= lower
                                total += len(candidates)
                                if len(maxima)>1:
                                    ties += len(candidates)
                                if C & Z and C & ~Z:
                                    cross += len(candidates)
                            # Negative control: skip the closed-world
                            # condition on the unoccupied vertices of Z.
                            if not trace and any(
                                D.bit_count() == alpha and (C & D).bit_count() < lower
                                for D in independent):
                                failure += 1
    return total,ties,cross,failure


def families(p,q):
    assert 0 < 4*q < p
    # Vertices identified by a kind and a numeric label.
    for b in (0,1,2):
        size = p-2*q*b
        S = {("s",i) for i in range(p)}
        B = [{(side,i) for i in range(p)} for side in range(b)]
        discard = [{("s",i) for i in range(2*q*j, 2*q*(j+1))}
                   for j in range(b)]
        wall = set.union(set(), *B, *discard) if b == 1 else set()
        movable = sorted(S-set.union(set(), *discard))
        edges = set()

        def connect(A,C):
            for x in A:
                for y in C:
                    edges.add((x,y))
                    edges.add((y,x))

        for j in range(b):
            connect(B[j],discard[j])
        groups = []
        if b == 2:
            connect(*B)
            D = set(movable)
        else:
            D = {("y",i) for _,i in movable}
            for start in range(0,size,q):
                L = set(movable[start:start+q])
                R = {("y",i) for _,i in L}
                groups.append((L,R))
                connect(L,R)
        X = S | D | set.union(set(), *B)
        forbid = {y for x,y in edges if any(x in T for T in B)}
        assert len(S & forbid) == 2*q*b and len(D) == size
        assert not (S-forbid) & wall and not (wall|forbid) & D
        assert X - (wall|forbid) == set(movable) | D
        # Maximum certified without optimization: after the forced zeros
        # on the wall, allowed graph is disjoint K_{d,d} or edgeless.
        if b < 2:
            assert all(len(L) == len(R) <= q for L,R in groups)
            assert sum(len(L) for L,R in groups) == len(D)
            assert len(groups[0][0]) == q
        else:
            assert len(X - forbid) == size
        adj = {v:set() for v in X}
        for u,v in edges:
            adj[u].add(v)
        for rep in B + [S]*(2-b):
            current = set(rep)
            assert all(not adj[u] & current for u in current)
            worst = len(current)
            if rep in B:
                moves = [D-current, current-D]
            else:
                moves = [wall & S] + [A for pair in groups for A in pair]
            for visit in moves:
                for v in visit:
                    current ^= {v}
                    if v in current:
                        assert not adj[v] & current
                    worst = min(worst,len(current))
            assert current == D
            assert worst == (size if rep in B else size-q)


if __name__ == "__main__":
    print("local, ties, mixed interior, negative controls:", check(4))
    k=0
    for r in (5,8,12):
        for p in range(r,61):
            families(p,p//r)
            k += 3
    print("tight side-bound families:", k)
    print("PASS")
