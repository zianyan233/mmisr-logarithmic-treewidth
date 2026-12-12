"""Independent exact tests for the adaptive separator and routing lemmas.

Python 3.10+, no dependencies. This is not the list-building search algorithm:
it tests branch slices on known independent inputs, including repeated
descents with the original constants and actual exported TAR moves.
"""
from itertools import combinations_with_replacement, product
from collections import Counter

if not __debug__:
    raise SystemExit("Assertions required; disable -O/PYTHONOPTIMIZE.")


def atoms(M):
    while M:
        x = M & -M
        yield x
        M -= x


def first(M, count):
    if not count:
        return 0
    out = 0
    for bit in atoms(M):
        out |= bit
        count -= 1
        if not count:
            return out
    raise ValueError("insufficient vertices")


def exhaustive():
    """Two unrooted four-node tree shapes, every nonempty subtree support
    multiset of four graph vertices, every simple subgraph of its overlap
    graph, every residual domain R, every bound h=0..3. Root at a leaf.
    Bag subtrees may be repeated, regions empty of graph vertices, and R
    need not be connected. Graph components always use the full graph.
    """
    counts = Counter()
    for parent in ((1, 2, 3), (2, 2, 3)):
        def joined(Z):
            return Z.bit_count() == 1 + sum(
                (Z >> i) & (Z >> j) & 1 for i, j in enumerate(parent))

        options = [x for x in range(1, 16) if joined(x)]
        for supp in combinations_with_replacement(options, 4):
            bag = [sum(1 << j for j, x in enumerate(supp) if x >> i & 1)
                   for i in range(4)]
            contained = [sum(1 << j for j, x in enumerate(supp) if not x & ~T)
                         for T in range(16)]
            E = [(i, j) for i, a in enumerate(supp) for j, b in enumerate(supp)
                 if i < j and a & b]
            for mask in range(1 << len(E)):
                adj = [0] * 4
                for e, (i, j) in enumerate(E):
                    if mask >> e & 1:
                        adj[i] |= 1 << j
                        adj[j] |= 1 << i

                def neigh(S):
                    N = 0
                    for i in range(4):
                        if S >> i & 1:
                            N |= adj[i]
                    return N

                N = [neigh(S) for S in range(16)]
                ind = [S for S in range(16) if not S & N[S]]
                opt = [max((S for S in ind if not S & ~D), key=int.bit_count)
                       for D in range(16)]
                seen = {}

                def comps(X):
                    if X not in seen:
                        rem = 15 ^ X
                        cs = []
                        while rem:
                            C = rem & -rem
                            while (nxt := N[C] & rem & ~C):
                                C |= nxt
                            cs.append(C)
                            rem ^= C
                        seen[X] = cs
                    return seen[X]

                counts["graphs_with_supports"] += 1
                for R, h in product(range(16), range(4)):
                    region = [1 << i for i in range(4)]
                    charge = X = k = 0
                    for j, T in enumerate(region):
                        W = opt[R & contained[T]]
                        if W.bit_count() > h:
                            assert not charge & (W | N[W])
                            charge |= W
                            X |= bag[j]
                            k += 1
                        elif j != 3:
                            region[parent[j]] |= T
                    assert k * (h + 1) <= charge.bit_count() <= opt[R].bit_count()
                    for C in comps(X):
                        assert opt[R & C].bit_count() <= h
                    counts["separator_checks"] += 1
                    counts["at_least_two_marks"] += k >= 2
    return counts


def runs(x):
    """Maximal intervals for a path encoded by consecutive bits."""
    while x:
        r = x & ~(x + (x & -x))
        yield r
        x ^= r


class Fan:
    """Path with a universal vertex. Bag i: {hub,2i−1,2i,2i+1}, omitting
    negative labels. The root is the last bag. A marked node removes
    the hub, so all remaining components are actual path intervals.
    """
    t = 4

    def __init__(self, n):
        self.n = n
        self.hub = 1 << (2*n)
        self.line = self.hub - 1
        self.V = self.line | self.hub
        self.even = self.line // 3
        self.odd = self.even << 1

    def N(self, U):
        x = U & self.line
        return ((self.line if U & self.hub else 0) |
                (self.hub if x else 0) | ((x >> 1 | x << 1) & self.line))

    def ind(self, U):
        return not (U & (~self.V | self.N(U)))

    def comps(self, X):
        return tuple(runs(self.line & ~X)) if X & self.hub else (self.V & ~X,)

    def mis(self, domain):
        """On each path interval take alternating vertices starting on
        the left. Pairs of consecutive vertices give a matching upper bound."""
        ans = 0
        bound = 0
        for C in runs(domain & self.line):
            ans |= C & (self.even if C & -C & self.even else self.odd)
            bound += (C.bit_count() + 1) // 2
        assert ans.bit_count() == bound and self.ind(ans)
        return ans or (domain & self.hub)

    def extend(self, X, A, forbidden=0):
        assert self.ind(A) and not A & (~X | forbidden)
        ans = A | self.mis(self.V & ~(X | self.N(A) | forbidden))
        assert self.ind(ans) and not ans & forbidden and ans & X == A
        return ans

    def separate(self, R, h):
        """Scan bag intervals. When [a..i] is unsealed it contains
        exactly path supports 2a..2i, plus the final vertex if i is the
        last bag, plus the hub only for the complete interval.
        """
        a = X = charge = marks = 0
        for i in range(self.n):
            hi = 2*i+1 + (i == self.n-1)
            W = R & ((1 << hi) - (1 << (2*a)))
            if i == self.n-1 and not a:
                W |= R & self.hub
            if W.bit_count() <= h:
                continue
            T = self.mis(W)
            if T.bit_count() > h:
                assert not charge & (T | self.N(T))
                charge |= T
                marks += 1
                X |= self.hub | (7 << (2*i+1)) >> 2
                a = i+1
        assert X.bit_count() <= marks*self.t
        assert marks * (h+1) <= charge.bit_count() <= self.mis(R).bit_count()
        for C in self.comps(X):
            assert self.mis(C & R).bit_count() <= h
        return X

    def trajectory(self, p, r, totals, factor=1):
        """Follow selected large branches; final bank/cut tests are
        performed against explicit common p-sets after this replay.
        """
        q = p // r
        L, h = 4*r+2, p+2*self.t
        M = 2*L*h
        A = Y = seen_Z = 0
        high = []
        cut = None
        while True:
            assert self.ind(A) and not A & ~Y
            assert len(high) < 2*r and Y.bit_count() <= 4*r*L*self.t
            R = self.V & ~(Y | self.N(A))
            opt = self.mis(R)
            if opt.bit_count() < M:
                X = Y | self.separate(R, q)
                assert (X.bit_count()-Y.bit_count())*(q+1) <= M*self.t
                assert X.bit_count()*p <= 6*r*L*self.t*p + 4*r*L*self.t**2
                cut = Y, A, X
                totals["small_terminals"] += 1
                break
            W = first(opt, M)
            Z = self.separate(W, h)
            assert Z.bit_count() <= 2*L*self.t
            seen_Z |= Z
            assert (W & ~(Y|Z)).bit_count() >= L*h
            block = 0
            banks = []
            for C in self.comps(Y|Z):
                assert (C&W).bit_count() <= h
                block |= C
                if (block&W).bit_count() >= p:
                    assert (block&W).bit_count() < p+h
                    B = first(block&W, p)
                    assert self.ind(B) and not self.N(B) & A
                    banks.append((block, B))
                    block = 0
                    if len(banks) == 2*r+1:
                        break
            assert len(banks) == 2*r+1
            totals["large_nodes"] += 1
            high.append((Y,A,Z,banks))
            if A.bit_count()+q+1 > factor*p:
                # With factor=1 reserve another p tokens for shared sets.
                break
            extra = first(Z & self.odd & ~Y, q+1)
            A |= extra
            Y |= Z
            assert A.bit_count() <= 2*p and not A & ~Y
            totals["adaptive_descents"] += 1
            totals["descents_blocking_later_vertices"] += bool(self.N(A) & ~Y)
        return high, cut, seen_Z

    def route(self, desc, D, q, totals):
        """Export single edits, replay each on the original graph and
        check every intermediate state, not just the calculated bound."""
        X, H = desc
        moves = 0
        curr = H
        worst = H.bit_count()

        def toggle(U, present):
            nonlocal curr, moves, worst
            for t in atoms(U):
                assert bool(curr&t) == present
                curr ^= t
                assert self.ind(curr)
                worst = min(worst, curr.bit_count())
                moves += 1

        if X is None:
            assert not self.N(H) & D
            floor = min(H.bit_count(), D.bit_count())
            toggle(D & ~H, False)
            toggle(H & ~D, True)
        else:
            floor = (X & H & D).bit_count() - q
            toggle(X & H & ~D, True)
            for C in self.comps(X):
                floor += min(q, (H&C).bit_count(), (D&C).bit_count())
                toggle(C & H, True)
                toggle(C & D, False)
            toggle(X & D & ~H, False)
        assert curr == D and worst >= floor and moves <= 2*self.V.bit_count()
        totals["single_edits"] += moves
        return floor

    def bridge(self, p, r, left, right, S, totals):
        q = p // r
        Z = forbid = 0
        nbank = 0
        for X, H in (left,right):
            assert self.ind(H) and H.bit_count() >= p
            if X is None:
                assert (self.N(H) & S).bit_count() <= 2*q
                forbid |= self.N(H)
                nbank += 1
            else:
                Z |= X
                assert not (S & X & ~H)
                assert all((S & C).bit_count() <= q for C in self.comps(X))
        surviving = S & ~forbid
        assert surviving.bit_count() >= p - 2*nbank*q
        D = self.extend(Z, surviving & Z, forbid)
        assert D.bit_count() >= surviving.bit_count()
        for desc in (left, right):
            X, H = desc
            if X is not None:
                for C in self.comps(X):
                    count = (surviving&C).bit_count()
                    assert count <= min(q,(D&C).bit_count(),(H&C).bit_count())
            assert self.route(desc,D,q,totals) >= p-4*q
        totals[("cut_cut", "bank_cut", "bank_bank")[nbank]] += 1

    def stress(self, p, r, totals):
        q = p // r
        high, cut, Zall = self.trajectory(p,r,totals)
        S = first(self.odd & ~Zall, p)
        Bds, Cds = [], []
        for Y,A,Z,banks in high:
            U = A | S
            assert p <= U.bit_count() <= 2*p and U & Y == A and not U & (Z & ~Y)
            use = [(self.N(B) & U, B) for block, B in banks if (block&U).bit_count() <= q]
            assert use and all(t.bit_count() <= 2*q for t,_ in use)
            Bds.append((None,max(use,key=lambda z:z[0].bit_count())[1]))
        if cut:
            Y,A,X = cut
            U = A | S
            assert U & Y == A
            other = self.odd & X & ~(Y|S)
            for G in [U, U | (other & -other)]:
                if G.bit_count() <= 2*p:
                    H = self.extend(X,X&G)
                    assert H.bit_count() >= G.bit_count()
                    assert all((G&C).bit_count() <= q for C in self.comps(X))
                    Cds.append((X,H))
        path = [(None,S)] + Bds + Cds + [(None,S | (high[-1][1] if high else 0))]
        for left,right in zip(path,path[1:]):
            self.bridge(p,r,left,right,S,totals)
        # Worst two-bank trimming: two valid root banks. Select one odd
        # neighbour in each own block and one distinct odd neighbour on
        # the separator. These banks still cover S by the conflict rule
        # even though the light-Z sufficient condition need not hold.
        if high and q == 1:
            Y,A,Z,banks = high[0]
            picked, target = [], 0
            for group,B in banks:
                N = self.N(B) & self.odd
                if N & target:
                    continue
                edge = N & Z
                local = N & group
                if edge and local:
                    target |= (edge & -edge) | (local & -local)
                    picked.append((None,B))
                    if len(picked) == 2:
                        break
            assert len(picked) == 2
            neighbors = self.N(picked[0][1]) | self.N(picked[1][1])
            target |= first(self.odd & ~neighbors, p-4)
            assert target.bit_count() == p and (target & neighbors).bit_count() == 4*q
            self.bridge(p,r,*picked,target,totals)
            totals["tight_trimming"] += 1


def stress():
    totals = Counter()
    for r,p in ((5,1),(5,5),(5,9),(5,10),(5,17),(8,8),(8,14),(12,20)):
        M = 2*(4*r+2)*(p+8)
        for delta in (-8,0,30,600):
            G = Fan(M+delta)
            G.stress(p,r,totals)
            totals["fan_instances"] += 1
    # A tight number of descents with a single fixed independent set U.
    # Check the retrospective branch constraints for U at every level.
    p, r = 49, 5
    q = p//r
    G = Fan(2*(4*r+2)*(p+8) + 1200)
    high,cut,_ = G.trajectory(p,r,totals,factor=2)
    assert cut is None and len(high)-1 == 2*r-1
    U = high[-1][1]
    assert G.ind(U) and p <= U.bit_count() <= 2*p
    for i,(Y,A,Z,banks) in enumerate(high):
        assert U & Y == A
        k = (U & (Z & ~Y)).bit_count()
        if i+1 < len(high):
            assert k == q+1
        else:
            assert k == 0
            assert any((U & G.N(B)).bit_count() <= 2*q for _,B in banks)
    totals["tight_depth"] = len(high)-1
    totals["fan_instances"] += 1
    return totals


if __name__ == "__main__":
    print("separator:", dict(sorted(exhaustive().items())))
    print("adaptive:", dict(sorted(stress().items())))
    print("PASS")
