"""Deterministic finite checks using the literal one-token state graph."""
import json
from collections import Counter, deque
from itertools import combinations, product
from solver import Graph


def require(ok):
    if not ok:
        raise ArithmeticError("reference and literal model disagree")


def graph(n, edges):
    v = [0]*n
    for i, j in edges:
        v[i] |= 1 << j
        v[j] |= 1 << i
    return tuple(v)


def path_layout(adj):
    # Last-neighbor path decomposition, vertices numbered in the given order.
    bags = []
    for t, _ in enumerate(adj):
        bags.append((1 << t) | sum(1 << v for v in range(t) if adj[v] >> t))
    return bags or [0], list(range(-1, len(bags)-1)) or [-1]


def literal(adj):
    n = len(adj)
    edges = [(i,j) for i in range(n) for j in range(i) if adj[i] >> j & 1]
    states = {x for x in range(1 << n)
              if all(not (x >> i & x >> j & 1) for i,j in edges)}
    # Widest-path ground truth by explicit BFS, freshly thresholded at each p.
    out = {}
    for k in range(n + 1):
        todo = {x for x in states if x.bit_count() >= k}
        while todo:
            c = {todo.pop()}
            queue = deque(c)
            while queue:
                x = queue.popleft()
                for i in range(n):
                    y = x ^ (1 << i)
                    if y in todo:
                        todo.remove(y)
                        c.add(y)
                        queue.append(y)
            for x,y in product(c,repeat=2):
                out[x,y] = k
    return states, out


def check(G, I, J, path, floor):
    require(path[0] == I and path[-1] == J)
    for x in path:
        require(0 <= x <= G.V and x.bit_count() >= floor)
        for u,a in enumerate(G.g):
            require(not (x >> u & 1 and a & x))
    require(all((x ^ y).bit_count() == 1 for x,y in zip(path,path[1:])))
    return min(x.bit_count() for x in path)


def small(c):
    for n in range(5):
        E = tuple(combinations(range(n),2))
        for mask in range(1 << len(E)):
            adj = graph(n,(e for i,e in enumerate(E) if mask >> i & 1))
            states, values = literal(adj)
            c["graphs"] += 1
            for layout in [path_layout(adj), ([(1<<n)-1],[-1])]:
                G = Graph(adj,*layout)
                c["layouts"] += 1
                for domain in range(1 << n):
                    truth = max(y.bit_count() for y in states if not y & ~domain)
                    require(G.optimum(domain) in states)
                    require(G.optimum(domain).bit_count() == truth)
                    c["mis_domains"] += 1
                for I,J in product(sorted(states), repeat=2):
                    phi = min(I.bit_count(), J.bit_count())
                    for p in range(1,phi+1):
                        path = G.threshold(I,J,p,8)
                        require((path is not None) == (values[I,J] >= p))
                        c["targets_q0"] += 1
                        if path is not None:
                            check(G,I,J,path,p)
                            c["edits_q0"] += len(path)-1
                    v,path = G.solve(I,J,8)
                    require(v == values[I,J] == check(G,I,J,path,v))
                    c["ordered_solves"] += 1


def two_shores(c):
    for r in [5,6,7,8,9]:
        # K_4,4 plus r−4 isolates. Every path must evacuate one shore
        # before the other appears, so true value equals r−4.
        adj = graph(r+4,product(range(4),range(4,8)))
        G = Graph(adj,*path_layout(adj))
        isolate = ((1 << (r+4))-1) ^ 255
        I,J = 15 | isolate, 240 | isolate
        path = G.threshold(I,J,r,r)
        require(check(G,I,J,path,r-4) == r-4)
        value, answer = G.solve(I,J,r)
        require(check(G,I,J,answer,r-4) == value == r-4)
        c["accepted_above_optimum"] += 1


def seam(c):
    # Endpoint banks have no common relay of adequate size; cuts needed.
    for n in [6,8,10]:
        adj = graph(n,((i,i+1) for i in range(n-1)))
        G = Graph(adj,*path_layout(adj))
        I = sum(1 << i for i in range(0,n,2))
        J = G.V ^ I
        r,p = 8,n//2-1
        states, scores = literal(adj)
        require(scores[I,J] == p and I in states and J in states)
        require(G.link(("bank",0,I),("bank",0,J),p,0) is None)
        path = G.threshold(I,J,p,r)
        require(check(G,I,J,path,p) == p)
        c["cut_only_paths"] += 1
        c["cut_only_edits"] += len(path)-1


def bank(c):
    # Real (not reduced) branching thresholds. A center hits the separator,
    # forces a descent and blocks its leaves. Distinct banks still connect.
    for r,p in [(5,1),(8,1),(8,8)]:
        M = 2*(4*r + 2)*(p+4)
        adj = graph(M+1,((0,i) for i in range(1,M+1)))
        G = Graph(adj,[1]+[1 | 1 << i for i in range(1,M+1)],[-1]+[0]*M)
        I = ((1 << p)-1) << 1
        J = I << p
        answer = G.threshold(I,J,p,r)
        require(check(G,I,J,answer,p) == p)
        if p == 1:
            require(G.threshold(1,I,p,r) is None)
            require(G.stats["descents"] > 0)
            c["rejected_center_targets"] += 1
        require(G.stats["stock"] > 0)
        c["bank_stocks"] += G.stats["stock"]
        c["bank_descents"] += G.stats["descents"]
        c["bank_edits"] += len(answer)-1


def positive_slack(c):
    # A path on 2p vertices, parity endpoints, OPT=p-1. The right-to-left
    # shift attains it; the starting set is maximum so the first move loses 1.
    for p in range(8, 12):
        n = 2*p
        r = 8
        adj = graph(n, ((i,i+1) for i in range(n-1)))
        G = Graph(adj, *path_layout(adj))
        I = sum(1 << i for i in range(0,n,2))
        J = G.V ^ I
        require(G.link(("bank",0,I),("bank",0,J),p,1) is None)
        answer = G.threshold(I,J,p,r)
        v = check(G,I,J,answer,p-4)
        require(v <= p-1 and 2*v >= p-1)
        c["slack_cut_edits"] += len(answer)-1
        c["slack_cut_paths"] += 1
    # Real large node with q=1, two forced separator tokens and six isolates.
    r,p = 8,8
    M = 2*(4*r+2)*(p+6)
    leaves = range(2, M+2)
    isolated = range(M+2, M+8)
    a = graph(M+8, product((0,1), leaves))
    bags = [3] + [3 | (1 << i) for i in leaves] + [1 << i for i in isolated]
    G = Graph(a, bags, [-1]+[0]*(M+6))
    tail = sum(1 << i for i in isolated)
    I,J = tail | 3, ((1 << p)-1) << 2
    # The first leaf requires removing both centers; OPT=6.
    ans = G.threshold(I,J,p,r)
    require(G.stats["descents"] > 0)
    require(check(G,I,J,ans,4) == 6)
    c["slack_bank_descents"] += G.stats["descents"]
    c["slack_bank_edits"] += len(ans)-1


if __name__ == "__main__":
    counter = Counter()
    small(counter)
    seam(counter)
    two_shores(counter)
    bank(counter)
    positive_slack(counter)
    print(json.dumps(dict(counter), sort_keys=True, indent=2))

