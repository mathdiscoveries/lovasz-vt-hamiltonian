#!/usr/bin/env python3
"""Self-contained hermetic verification script for lovasz-vt-hamiltonian.

Independently computes and verifies:
  1. Theorem 6-7 & Propositions 8-9 finite-n circumference envelopes B_new(n),
     B_DeVos(n), and B_Babai(n) across 3 <= n <= 2500, unique equality (5,1125,75),
     crossovers n = 64 vs n = 445, Ma-Zhao (2025) smooth power-law crossover
     (581,420,098) and continuous-relaxation crossover (13,226,845), and exact
     Zarankiewicz z(5,5;3,3) = 20 across all 12,650 21-edge subgraphs.
  2. Propositions 24-26 constructive clique-replacement witnesses B_14, G_17, G_26,
     plus exact enumeration of all 84 spanning 2-factors of Coxeter (all 14+14).
  3. Lemma 27 involution counts, finite tests of the Theorem 32 congruences,
     and the separate parameter counts for generalized Petersen graphs in Section 5.1.
  4. COMPLETE exhaustive 1 <= n <= 15 vertex-transitive census (all 28 finite
     groups of order <= 15 plus the 6 non-Cayley VT graphs = 269 VT graphs,
     verified per order against OEIS A006799, A006800, A185959), exact cycle and
     (0 -> u) path counts by formula or Held-Karp for all 214 connected d >= 3 VT
     graphs through n = 15 (including all 43 connected d >= 3 graphs at n = 15:
     7 of degree 4, 12 of degree 6, and 24 of degree >= 8; and all 6 named
     4-regular circulants verified individually without sorting), H*-connectedness,
     and per-order minima with selected examples (M_8 = 5, GP(5,1) = 5 vs M_10 = 8,
     GP(7,1) = 7 vs M_14 = 10, L(P_10) = 160 vs Ci_15(1,2) = 325).

The two integer envelopes are inverted at successive heights to locate their
first strict reversal, once for the unrounded one-hit cut and once for the
floored integer cut floor(sqrt(10) m^(3/2) + 3m/2). Output consists of the
verified values and check records.
"""

# Standard Library
from collections import deque
from decimal import Decimal, getcontext
from functools import lru_cache
from itertools import combinations, count, permutations
import math
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

# First Party
from ouropen_emit import Emitter


def ceil_sqrt(m):
    """Exact integer ceiling of sqrt(m)."""
    return 0 if m <= 0 else math.isqrt(m - 1) + 1


def ceil_div(a, b):
    """Exact integer ceiling of a / b for positive b."""
    return (a + b - 1) // b


def s_elem(k):
    """Refined separator cap s_elem(k) from Lemma 5."""
    if k == 3:
        return 9
    if k == 4:
        return 18
    return k * (k + 1)


def babai_bound(n):
    """Babai (1979) universal lower bound min(n, ceil(sqrt(3n)))."""
    return min(n, ceil_sqrt(3 * n))


def b_new(n, cap_five=None):
    """Sharpened finite-n envelope B_new(n)."""
    best = n
    k_lim = min(n + 3, max(25, math.isqrt(n) + 5))
    for k in range(3, k_lim + 1):
        cap = cap_five if k == 5 and cap_five is not None else s_elem(k)
        val = max(ceil_sqrt(k * n), ceil_div(2 * n, cap))
        if val < best:
            best = val
    return best


def b_devos(n):
    """DeVos (2023) elementary finite-n envelope B_DeVos(n)."""
    best = n
    k_lim = min(n + 3, max(25, math.isqrt(n) + 5))
    for k in range(3, k_lim + 1):
        val = max(ceil_sqrt(k * n), ceil_div(n, k * (k + 1)))
        if val < best:
            best = val
    return best


def one_hit_cap_floor(k):
    """Integer cut size floor(sqrt(10) k^(3/2) + 3k/2) of the one-hit cut."""
    return (math.isqrt(40 * k**3) + 3 * k) // 2


def inverse_orders(mode):
    """Yield the largest admissible order at each integer height t >= 3.

    mode is 'one_hit' (unrounded Ma-Zhao cut), 'one_hit_floor' (integer
    cut floor(sqrt(10) m^(3/2) + 3m/2)) or 'new' (our cut s_elem(m) / 2).
    """
    m = 3

    def cut_bound(k, t):
        if mode == 'one_hit':
            return (math.isqrt(40 * k**3 * t*t) + 3 * k * t) // 2
        if mode == 'one_hit_floor':
            return t * one_hit_cap_floor(k)
        return t * s_elem(k) // 2

    def last_height(k):
        # The two constraints switch order at t = k times the cut cap.
        if mode == 'one_hit':
            return (math.isqrt(40 * k**5) + 3 * k**2) // 2
        if mode == 'one_hit_floor':
            return k * one_hit_cap_floor(k)
        return k * s_elem(k) // 2

    threshold = last_height(m)
    for t in count(3):
        while t > threshold:
            m += 1
            threshold = last_height(m)
        # From m onward floor(t^2/k) is nonincreasing. The cut bound
        # below m is largest at m-1, which is admissible only if m > 3.
        largest = max(t, t*t // m)
        if m > 3:
            largest = max(largest, cut_bound(m - 1, t))
        yield largest


def discrete_reversal(mode='one_hit'):
    """Return the first (n, t) at which the one-hit envelope admits fewer orders."""
    limits = zip(inverse_orders(mode), inverse_orders('new'))
    for t, (mz_limit, new_limit) in enumerate(limits, start=3):
        if mz_limit < new_limit:
            return mz_limit + 1, t


def verify_same_endpoint_caps():
    """Verify exact same-endpoint rerouting caps s_elem(3) = 9 and s_elem(4) = 18."""
    caps = {}
    for k in (3, 4):
        edges = list(combinations(range(k), 2))
        cycles = []
        for perm in permutations(range(1, k)):
            seq = (0,) + perm
            cyc = frozenset(
                (min(seq[i], seq[(i + 1) % k]), max(seq[i], seq[(i + 1) % k]))
                for i in range(k)
            )
            if cyc not in cycles:
                cycles.append(cyc)
        max_paths = 0
        for e1 in cycles:
            for e2 in cycles:
                e1_list = list(e1)
                e2_list = list(e2)
                for m1 in range(1 << k):
                    u1 = {e1_list[i] for i in range(k) if (m1 >> i) & 1}
                    for m2 in range(1 << k):
                        u2 = {e2_list[i] for i in range(k) if (m2 >> i) & 1}
                        cnt = len(u1) * len(u2) - len(u1 & u2)
                        if cnt > max_paths:
                            max_paths = cnt
        caps[k] = k + max_paths
    return caps[3], caps[4]


def verify_zarankiewicz_55_33():
    """Verify exact z(5,5;3,3) = 20 across all C(25,21) = 12,650 21-edge subgraphs of K_{5,5}."""
    row_triples = list(combinations(range(5), 3))
    col_masks_ge3 = [m for m in range(32) if m.bit_count() >= 3]
    checked = 0
    for dropped in combinations(range(25), 4):
        checked += 1
        rows = [31, 31, 31, 31, 31]
        for idx in dropped:
            rows[idx // 5] &= ~(1 << (idx % 5))
        has_k33 = False
        for r0, r1, r2 in row_triples:
            if (rows[r0] & rows[r1] & rows[r2]).bit_count() >= 3:
                has_k33 = True
                break
        if not has_k33:
            raise AssertionError('Found 21-edge K_{3,3}-free subgraph of K_{5,5}')
    rows20 = [31 ^ (1 << i) for i in range(5)]
    for r0, r1, r2 in row_triples:
        assert (rows20[r0] & rows20[r1] & rows20[r2]).bit_count() < 3
    assert len(col_masks_ge3) == 16
    return 20, checked


def verify_s5_involutions():
    """Count S_5 involutions and check fixed 2-subsets of Fin 5."""
    pairs = list(combinations(range(5), 2))
    involutions = 0
    transpositions = 0
    double_transpositions = 0
    derangement_involutions = 0
    for p in permutations(range(5)):
        if p == (0, 1, 2, 3, 4):
            continue
        if all(p[p[i]] == i for i in range(5)):
            involutions += 1
            moved = sum(1 for i in range(5) if p[i] != i)
            if moved == 2:
                transpositions += 1
            elif moved == 4:
                double_transpositions += 1
            fixed_pairs = sum(
                1 for a, b in pairs if tuple(sorted((p[a], p[b]))) == (a, b)
            )
            if fixed_pairs == 0:
                derangement_involutions += 1
    assert derangement_involutions == 0
    return involutions, transpositions, double_transpositions


def verify_gp_collision_census():
    """Check the arithmetic collision in Theorem 32 for 0 <= m <= 2000.

    For 3 <= n <= 15 and 1 <= k < n/2, count parameter pairs satisfying
    the Frucht-Graver-Watkins vertex-transitivity criterion and pairs
    in Alspach's non-Hamiltonian family. Neither loop constructs graphs
    or identifies isomorphic presentations.
    """
    coll_m = []
    for m in range(2001):
        n = 6 * m + 5
        k2 = 3 * m + 2
        c1 = (4 % n in (1, n - 1))
        c2 = ((k2 * k2) % n in (1, n - 1))
        if c1 or c2 or n == 10:
            coll_m.append(m)
    assert coll_m == [0]

    total = vt = nonham = 0
    for n in range(3, 16):
        for k in range(1, (n + 1) // 2):
            total += 1
            is_vt = (n == 10 and k == 2) or ((k * k) % n in (1, n - 1))
            is_nonham = (n % 6 == 5) and (k in (2, (n - 1) // 2))
            if is_vt:
                vt += 1
            if is_nonham:
                nonham += 1
    return total, vt, nonham


def is_connected(adj):
    """Check connectivity of bitmask adjacency graph."""
    n = len(adj)
    if n == 0:
        return True
    seen = 1
    stack = [0]
    while stack:
        u = stack.pop()
        nbrs = adj[u] & ~seen
        while nbrs:
            lb = nbrs & -nbrs
            v = lb.bit_length() - 1
            seen |= lb
            stack.append(v)
            nbrs ^= lb
    return seen == (1 << n) - 1


def bipartition_colors(adj):
    """Return 2-coloring list if bipartite, else None."""
    n = len(adj)
    color = [-1] * n
    for s in range(n):
        if color[s] != -1:
            continue
        color[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            m = adj[u]
            while m:
                lb = m & -m
                v = lb.bit_length() - 1
                m ^= lb
                if color[v] == -1:
                    color[v] = 1 - color[u]
                    q.append(v)
                elif color[v] == color[u]:
                    return None
    return color


def build_clique_replacement(adj):
    """Build d-clique replacement K(G) on darts (u, v)."""
    n = len(adj)
    darts = []
    idx = {}
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                idx[(u, v)] = len(darts)
                darts.append((u, v))
    k_adj = [set() for _ in range(len(darts))]
    by_u = [[] for _ in range(n)]
    for i, (u, v) in enumerate(darts):
        by_u[u].append(i)
        j = idx[(v, u)]
        k_adj[i].add(j)
    for fiber in by_u:
        for i in fiber:
            for j in fiber:
                if i != j:
                    k_adj[i].add(j)
    return darts, idx, k_adj


def lift_eulerian_to_clique_cycle(adj, h_adj):
    """Construct an explicit Hamiltonian cycle in K(G) from a connected even subgraph H <= G."""
    n = len(adj)
    rem = [set() for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if (h_adj[u] >> v) & 1:
                rem[u].add(v)
    stack = [0]
    circuit = []
    while stack:
        u = stack[-1]
        if rem[u]:
            v = min(rem[u])
            rem[u].remove(v)
            rem[v].remove(u)
            stack.append(v)
        else:
            circuit.append(stack.pop())
    circuit.reverse()
    edges = [(circuit[i], circuit[i + 1]) for i in range(len(circuit) - 1)]
    darts, idx, k_adj = build_clique_replacement(adj)
    used_at = [set() for _ in range(n)]
    for u, v in edges:
        used_at[u].add(v)
        used_at[v].add(u)
    unused_at = [
        [v for v in range(n) if ((adj[u] >> v) & 1) and v not in used_at[u]]
        for u in range(n)
    ]
    cycle = []
    injected = [False] * n
    m = len(edges)
    for i in range(m):
        u_prev, v = edges[i]
        v2, w_next = edges[(i + 1) % m]
        assert v == v2
        cycle.append(idx[(v, u_prev)])
        if not injected[v]:
            injected[v] = True
            for z in unused_at[v]:
                cycle.append(idx[(v, z)])
        cycle.append(idx[(v, w_next)])
    assert len(cycle) == len(darts) and len(set(cycle)) == len(darts)
    for i in range(len(cycle)):
        assert cycle[(i + 1) % len(cycle)] in k_adj[cycle[i]]
    return len(cycle)


def verify_healing_witnesses():
    """Verify B_14 (70 darts, bridged), G_17 (68-cycle), and G_26 (130-cycle)."""
    b14 = [0] * 14
    for half in (0, 7):
        for i in range(7):
            for j in range(i + 1, 7):
                if (i, j) not in ((0, 1), (0, 2), (3, 4), (5, 6)):
                    b14[half + i] |= 1 << (half + j)
                    b14[half + j] |= 1 << (half + i)
    b14[0] |= 1 << 7
    b14[7] |= 1 << 0
    assert all(r.bit_count() == 5 for r in b14) and is_connected(b14)
    b14_nobridge = list(b14)
    b14_nobridge[0] &= ~(1 << 7)
    b14_nobridge[7] &= ~(1 << 0)
    assert not is_connected(b14_nobridge)
    kb14, _, _ = build_clique_replacement(b14)

    g17 = [0] * 17
    g17[0] |= 1 << 1
    g17[1] |= 1 << 0
    for lobe in range(3):
        base = 2 + 5 * lobe
        for i in range(5):
            for j in range(i + 1, 5):
                if (i, j) != (0, 1):
                    g17[base + i] |= 1 << (base + j)
                    g17[base + j] |= 1 << (base + i)
        g17[0] |= 1 << base
        g17[base] |= 1 << 0
        g17[1] |= 1 << (base + 1)
        g17[base + 1] |= 1 << 1
    assert all(r.bit_count() == 4 for r in g17) and is_connected(g17)
    c68 = lift_eulerian_to_clique_cycle(g17, g17)
    assert c68 == 68

    g26 = [0] * 26
    g26[0] |= 1 << 1
    g26[1] |= 1 << 0
    h26 = [0] * 26
    for lobe in range(4):
        base = 2 + 6 * lobe
        for i in range(6):
            for j in range(i + 1, 6):
                if (i, j) != (0, 1):
                    g26[base + i] |= 1 << (base + j)
                    g26[base + j] |= 1 << (base + i)
                    if (i, j) not in ((0, 2), (1, 3), (4, 5)):
                        h26[base + i] |= 1 << (base + j)
                        h26[base + j] |= 1 << (base + i)
        g26[0] |= 1 << base
        g26[base] |= 1 << 0
        g26[1] |= 1 << (base + 1)
        g26[base + 1] |= 1 << 1
        h26[0] |= 1 << base
        h26[base] |= 1 << 0
        h26[1] |= 1 << (base + 1)
        h26[base + 1] |= 1 << 1
    assert all(r.bit_count() == 5 for r in g26) and is_connected(g26)
    assert all(r.bit_count() == 4 for r in h26) and is_connected(h26)
    c130 = lift_eulerian_to_clique_cycle(g26, h26)
    assert c130 == 130
    return len(kb14), c68, c130


@lru_cache(maxsize=None)
def subset_lanes(m):
    """Lay out one exact path count per visited subset in a Python integer."""
    # Even the sum over all endpoints for a fixed subset fits in one digit.
    width = math.factorial(m).bit_length()
    shifts = [width << v for v in range(m)]
    unseen = []
    for v, shift in enumerate(shifts):
        # The v-bit of the subset index is zero on alternating blocks.
        mask = (1 << shift) - 1
        for stride in shifts[v + 1:]:
            mask |= mask << stride
        unseen.append(mask)
    return shifts, unseen, width * ((1 << m) - 1)


def dense_endpoint_counts(adj):
    """Apply the Held-Karp transition to every subset digit simultaneously."""
    m = len(adj) - 1
    shifts, unseen, final_shift = subset_lanes(m)
    neighbors = [[u for u in range(m) if edges & (2 << u)]
                 for edges in adj[1:]]
    rows = [1 << shift if adj[0] & (2 << v) else 0
            for v, shift in enumerate(shifts)]
    for _ in range(1, m):
        # Sum paths over predecessors, discard those already visiting v,
        # and move each surviving digit to the subset that includes v.
        rows = [(sum(rows[u] for u in nbrs) & unseen[v]) << shifts[v]
                for v, nbrs in enumerate(neighbors)]
    return {v + 1: row >> final_shift for v, row in enumerate(rows)}


def count_ham_cycles_and_paths_hk(adj):
    """Count cycles and paths from 0 by formula on complete graphs, else by Held-Karp for n >= 3."""
    n = len(adj)
    if n <= 2:
        return 0, {}
    if all(r.bit_count() == n - 1 for r in adj):
        # Complete graph K_n: exact (n-1)!/2 cycles and (n-2)! paths from 0 to each u != 0.
        cyc = math.factorial(n - 1) // 2
        p_each = math.factorial(n - 2)
        return cyc, {u: p_each for u in range(1, n)}
    m = n - 1
    full = (1 << m) - 1
    adj_shifted = [adj[i + 1] >> 1 for i in range(m)]
    start_mask = adj[0] >> 1
    if adj[0].bit_count() >= 6 and m >= 10:
        paths = dense_endpoint_counts(adj)
        cycles = sum(c for v, c in paths.items() if adj[0] & (1 << v)) // 2
        return cycles, paths
    else:
        dp = {}
        for v in range(m):
            if (start_mask >> v) & 1:
                dp[1 << v] = {v: 1}
        for _ in range(m - 1):
            ndp = {}
            for mask, end_map in dp.items():
                unvisited = full ^ mask
                for u, cnt in end_map.items():
                    nxt = adj_shifted[u] & unvisited
                    while nxt:
                        lb = nxt & -nxt
                        w = lb.bit_length() - 1
                        nm = mask | lb
                        row = ndp.get(nm)
                        if row is None:
                            ndp[nm] = {w: cnt}
                        else:
                            row[w] = row.get(w, 0) + cnt
                        nxt ^= lb
            dp = ndp
        last = dp.get(full, {})
        paths = {v + 1: last.get(v, 0) for v in range(m)}
        cyc = sum(last.get(v, 0) for v in range(m) if (start_mask >> v) & 1) // 2
        return cyc, paths


def graph_from_edges(n, edges):
    """Build bitmask adjacency list from undirected edge pairs."""
    adj = [0] * n
    for u, v in edges:
        if u != v:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    return adj


def build_gp(n, k):
    """Generalized Petersen graph GP(n, k) on 2n vertices."""
    edges = []
    for i in range(n):
        edges.append((i, (i + 1) % n))
        edges.append((i, n + i))
        edges.append((n + i, n + ((i + k) % n)))
    return graph_from_edges(2 * n, edges)


def build_mobius_ladder(n):
    """Mobius ladder M_n on even n >= 4 vertices (n-cycle + antipodal chords)."""
    assert n % 2 == 0
    edges = []
    for i in range(n):
        edges.append((i, (i + 1) % n))
        edges.append((i, (i + n // 2) % n))
    return graph_from_edges(n, edges)


def build_noncayley_vt_le15():
    """Construct all 6 non-Cayley vertex-transitive graphs of orders n <= 15."""
    p10 = build_gp(5, 2)
    full10 = (1 << 10) - 1
    lk5 = [(full10 ^ (1 << u) ^ p10[u]) for u in range(10)]

    p_edges = [(u, v) for u in range(10) for v in range(u + 1, 10) if (p10[u] >> v) & 1]
    assert len(p_edges) == 15
    lp = [0] * 15
    for i in range(15):
        a, b = p_edges[i]
        for j in range(i + 1, 15):
            c, d = p_edges[j]
            if a in (c, d) or b in (c, d):
                lp[i] |= 1 << j
                lp[j] |= 1 << i

    pairs6 = list(combinations(range(6), 2))
    kg62 = [0] * 15
    lk6 = [0] * 15
    for i in range(15):
        for j in range(i + 1, 15):
            inter = len(set(pairs6[i]) & set(pairs6[j]))
            if inter == 0:
                kg62[i] |= 1 << j
                kg62[j] |= 1 << i
            elif inter == 1:
                lk6[i] |= 1 << j
                lk6[j] |= 1 << i

    full15 = (1 << 15) - 1
    comp_lp = [(full15 ^ (1 << u) ^ lp[u]) for u in range(15)]
    return [
        ('p10', 10, p10),
        ('lk5', 10, lk5),
        ('lp', 15, lp),
        ('kg62', 15, kg62),
        ('lk6', 15, lk6),
        ('comp_lp', 15, comp_lp),
    ]


def groups_of_order(n):
    """Return multiplication tables for all isomorphism classes of groups of order n (1 <= n <= 15)."""
    def make_table(elems, mul):
        idx = {e: i for i, e in enumerate(elems)}
        return [[idx[mul(a, b)] for b in elems] for a in elems]

    tables = []
    # Cyclic Z_n
    tables.append(make_table(list(range(n)), lambda a, b: (a + b) % n))
    if n == 4:
        elems = [(a, b) for a in range(2) for b in range(2)]
        tables.append(make_table(elems, lambda x, y: ((x[0] + y[0]) % 2, (x[1] + y[1]) % 2)))
    elif n == 6:
        # D_3 = S_3
        elems = [(r, s) for s in range(2) for r in range(3)]
        tables.append(make_table(elems, lambda x, y: (
            (x[0] + (y[0] if x[1] == 0 else -y[0])) % 3, x[1] ^ y[1]
        )))
    elif n == 8:
        # Z_4 x Z_2
        elems = [(a, b) for a in range(4) for b in range(2)]
        tables.append(make_table(elems, lambda x, y: ((x[0] + y[0]) % 4, (x[1] + y[1]) % 2)))
        # Z_2^3
        elems = [(a, b, c) for a in range(2) for b in range(2) for c in range(2)]
        tables.append(make_table(elems, lambda x, y: (
            (x[0] + y[0]) % 2, (x[1] + y[1]) % 2, (x[2] + y[2]) % 2
        )))
        # D_4
        elems = [(r, s) for s in range(2) for r in range(4)]
        tables.append(make_table(elems, lambda x, y: (
            (x[0] + (y[0] if x[1] == 0 else -y[0])) % 4, x[1] ^ y[1]
        )))
        # Q_8
        elems = [(r, s) for s in range(2) for r in range(4)]
        def mul_q8(x, y):
            r1, s1 = x
            r2, s2 = y
            if s1 == 0:
                return ((r1 + r2) % 4, s2)
            if s2 == 0:
                return ((r1 - r2) % 4, 1)
            return ((r1 - r2 + 2) % 4, 0)
        tables.append(make_table(elems, mul_q8))
    elif n == 9:
        elems = [(a, b) for a in range(3) for b in range(3)]
        tables.append(make_table(elems, lambda x, y: ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3)))
    elif n == 10:
        elems = [(r, s) for s in range(2) for r in range(5)]
        tables.append(make_table(elems, lambda x, y: (
            (x[0] + (y[0] if x[1] == 0 else -y[0])) % 5, x[1] ^ y[1]
        )))
    elif n == 12:
        # Z_6 x Z_2
        elems = [(a, b) for a in range(6) for b in range(2)]
        tables.append(make_table(elems, lambda x, y: ((x[0] + y[0]) % 6, (x[1] + y[1]) % 2)))
        # D_6
        elems = [(r, s) for s in range(2) for r in range(6)]
        tables.append(make_table(elems, lambda x, y: (
            (x[0] + (y[0] if x[1] == 0 else -y[0])) % 6, x[1] ^ y[1]
        )))
        # Dic_3: <a, b | a^6=1, b^2=a^3, b a = a^{-1} b>
        elems = [(r, s) for s in range(2) for r in range(6)]
        def mul_dic3(x, y):
            r1, s1 = x
            r2, s2 = y
            if s1 == 0:
                return ((r1 + r2) % 6, s2)
            if s2 == 0:
                return ((r1 - r2) % 6, 1)
            return ((r1 - r2 + 3) % 6, 0)
        tables.append(make_table(elems, mul_dic3))
        # A_4 (even permutations of 4 elements)
        even_perms = [
            p for p in permutations(range(4))
            if sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j]) % 2 == 0
        ]
        even_perms.sort()
        tables.append(make_table(even_perms, lambda p, q: tuple(p[q[i]] for i in range(4))))
    elif n == 14:
        elems = [(r, s) for s in range(2) for r in range(7)]
        tables.append(make_table(elems, lambda x, y: (
            (x[0] + (y[0] if x[1] == 0 else -y[0])) % 7, x[1] ^ y[1]
        )))
    return tables


def vt_graph_signature(adj):
    """Fast isomorphism-invariant signature for a vertex-transitive graph."""
    n = len(adj)
    d = adj[0].bit_count() if n else 0
    # Distance + common-neighbor histogram from vertex 0 (identical for all vertices by VT).
    dist = [-1] * n
    dist[0] = 0
    q = deque([0])
    while q:
        u = q.popleft()
        m = adj[u]
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            m ^= lb
            if dist[v] == -1:
                dist[v] = dist[u] + 1
                q.append(v)
    cn_by_dist = tuple(sorted((dist[v], (adj[0] & adj[v]).bit_count()) for v in range(1, n)))
    # Also 3-step walk counts from 0 to all vertices sorted with distance.
    w1 = [1 if ((adj[0] >> v) & 1) else 0 for v in range(n)]
    w2 = [sum(w1[u] for u in range(n) if (adj[v] >> u) & 1) for v in range(n)]
    w3 = [sum(w2[u] for u in range(n) if (adj[v] >> u) & 1) for v in range(n)]
    walks = tuple(sorted((dist[v], w1[v], w2[v], w3[v]) for v in range(n)))
    return (n, d, cn_by_dist, walks)


def are_vt_isomorphic(adj1, adj2):
    """Exact backtracking isomorphism test for two vertex-transitive graphs (fixes 0 -> 0)."""
    n = len(adj1)
    if n != len(adj2) or adj1[0].bit_count() != adj2[0].bit_count():
        return False
    if n <= 1:
        return True
    # Since both graphs are vertex-transitive, an isomorphism exists if and only if one maps 0 -> 0.
    # Compute BFS distances + 2-walk invariants from 0 to prune candidates sharply.
    def inv_from_0(adj):
        dist = [-1] * n
        dist[0] = 0
        q = deque([0])
        while q:
            u = q.popleft()
            m = adj[u]
            while m:
                lb = m & -m
                v = lb.bit_length() - 1
                m ^= lb
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    q.append(v)
        return [(dist[v], (adj[0] & adj[v]).bit_count()) for v in range(n)]

    inv1 = inv_from_0(adj1)
    inv2 = inv_from_0(adj2)
    # Order vertices 1..n-1 by rarest invariant first, then BFS distance.
    freq = {}
    for x in inv1[1:]:
        freq[x] = freq.get(x, 0) + 1
    order = sorted(range(1, n), key=lambda u: (freq[inv1[u]], inv1[u]))
    cands = {
        u: [v for v in range(1, n) if inv2[v] == inv1[u]]
        for u in order
    }
    if any(not cands[u] for u in order):
        return False

    mapping = [-1] * n
    mapping[0] = 0
    used = 1

    # Precompute already-placed predecessors in `order` for each step.
    placed_prefix = [0]
    preds = []
    for u in order:
        p_adj = []
        p_non = []
        for pu in placed_prefix:
            if (adj1[u] >> pu) & 1:
                p_adj.append(pu)
            else:
                p_non.append(pu)
        preds.append((u, p_adj, p_non))
        placed_prefix.append(u)

    def bt(step, used_mask):
        if step == len(preds):
            return True
        u, p_adj, p_non = preds[step]
        req_mask = 0
        forb_mask = 0
        for pu in p_adj:
            req_mask |= 1 << mapping[pu]
        for pu in p_non:
            forb_mask |= 1 << mapping[pu]
        for v in cands[u]:
            if (used_mask >> v) & 1:
                continue
            row = adj2[v]
            if (row & req_mask) == req_mask and (row & forb_mask) == 0:
                mapping[u] = v
                if bt(step + 1, used_mask | (1 << v)):
                    return True
                mapping[u] = -1
        return False

    return bt(0, used)


def enumerate_cayley_graphs(n):
    """Enumerate all non-isomorphic Cayley graphs of order n (1 <= n <= 15)."""
    by_sig = {}
    unique = []
    for tbl in groups_of_order(n):
        # Find identity (0 in all our tables) and inverse map.
        inv = [0] * n
        for a in range(n):
            for b in range(n):
                if tbl[a][b] == 0:
                    inv[a] = b
                    break
        # Partition non-identity elements into inverse pairs {a, a^{-1}}.
        pairs = []
        seen = {0}
        for a in range(1, n):
            if a in seen:
                continue
            b = inv[a]
            seen.add(a)
            seen.add(b)
            pairs.append((a,) if a == b else (a, b))
        # Generate all inverse-closed subsets of G \ {0}.
        num_pairs = len(pairs)
        for mask in range(1 << num_pairs):
            gen = []
            for i in range(num_pairs):
                if (mask >> i) & 1:
                    gen.extend(pairs[i])
            adj = [0] * n
            for g in range(n):
                row = 0
                for s in gen:
                    row |= 1 << tbl[g][s]
                adj[g] = row
            sig = vt_graph_signature(adj)
            bucket = by_sig.get(sig)
            if bucket is None:
                by_sig[sig] = [adj]
                unique.append(adj)
            elif not any(are_vt_isomorphic(adj, old) for old in bucket):
                bucket.append(adj)
                unique.append(adj)
    return unique


OEIS_PER_ORDER = {
    1: (1, 1, 1),
    2: (2, 1, 2),
    3: (2, 1, 2),
    4: (4, 2, 4),
    5: (3, 2, 3),
    6: (8, 5, 8),
    7: (4, 3, 4),
    8: (14, 10, 14),
    9: (9, 7, 9),
    10: (22, 18, 20),
    11: (8, 7, 8),
    12: (74, 64, 74),
    13: (14, 13, 14),
    14: (56, 51, 56),
    15: (48, 44, 44),
}


def verify_coxeter_2factors():
    """Enumerate all spanning 2-factors of Coxeter via perfect matchings; confirm 84 of type (14, 14)."""
    adj = [[] for _ in range(28)]
    steps = (1, 2, 3)
    for r, step in enumerate(steps):
        base = 7 * r
        for i in range(7):
            u = base + i
            for delta in (step, 7 - step):
                adj[u].append(base + (i + delta) % 7)
    for i in range(7):
        hub = 21 + i
        for r in range(3):
            v = 7 * r + i
            adj[hub].append(v)
            adj[v].append(hub)
    assert all(len(nb) == 3 for nb in adj)

    matched = [False] * 28
    match_edges = []
    profiles = []

    def backtrack():
        try:
            u = matched.index(False)
        except ValueError:
            mset = set(match_edges)
            # Complement of perfect matching in cubic graph is a spanning 2-factor.
            rem = [
                [v for v in adj[x] if (x, v) not in mset and (v, x) not in mset]
                for x in range(28)
            ]
            seen = [False] * 28
            lens = []
            for start in range(28):
                if seen[start]:
                    continue
                cnt = 0
                cur = start
                while not seen[cur]:
                    seen[cur] = True
                    cnt += 1
                    nxt = rem[cur][0] if not seen[rem[cur][0]] else rem[cur][1]
                    cur = nxt
                lens.append(cnt)
            lens.sort()
            profiles.append(tuple(lens))
            return
        matched[u] = True
        for v in adj[u]:
            if not matched[v]:
                matched[v] = True
                match_edges.append((u, v))
                backtrack()
                match_edges.pop()
                matched[v] = False
        matched[u] = False

    backtrack()
    assert len(profiles) == 84
    assert all(p == (14, 14) for p in profiles)
    return len(profiles)


def verify_complete_census_1_to_15(noncay_list):
    """Execute complete exhaustive 1 <= n <= 15 VT census (28 groups, 269 graphs) with formulas and Held-Karp."""
    noncay_by_n = {}
    for name, n, adj in noncay_list:
        noncay_by_n.setdefault(n, []).append((name, adj))

    groups_total = sum(len(groups_of_order(n)) for n in range(1, 16))
    vt_tot = conn_tot = cay_tot = noncay_tot = ham_tot = 0
    eligible_dge3_total = 0
    min_pos_by_n = {}
    hstar_exceptions = []

    n15_dge3_total = 0
    n15_d4_count = 0
    n15_d6_count = 0
    n15_d6_cayley_count = 0
    n15_dge8_count = 0
    n15_dense_count = 0
    n15_dense_min = None
    n15_dge8_cayley_count = 0
    n15_dge8_cayley_min = None

    for n in range(1, 16):
        cay_graphs = enumerate_cayley_graphs(n)
        nc_graphs = [adj for _, adj in noncay_by_n.get(n, [])]
        # Verify none of the non-Cayley graphs is isomorphic to any Cayley graph.
        for nc in nc_graphs:
            assert not any(are_vt_isomorphic(nc, cg) for cg in cay_graphs)
        all_vt = [(adj, True) for adj in cay_graphs] + [(adj, False) for adj in nc_graphs]

        vt_tot += len(all_vt)
        cay_tot += len(cay_graphs)
        noncay_tot += len(nc_graphs)

        conn_n = 0
        min_pos = None
        for adj, is_cay in all_vt:
            if not is_connected(adj):
                continue
            conn_n += 1
            conn_tot += 1
            d = adj[0].bit_count() if n > 1 else 0
            if n <= 2:
                continue
            if d == 2:
                # Connected 2-regular graph is C_n (Hamiltonian, 1 cycle).
                ham_tot += 1
                continue
            # Connected d >= 3: cycle and (0 -> u) path counts by formula or Held-Karp.
            eligible_dge3_total += 1
            cyc, paths = count_ham_cycles_and_paths_hk(adj)
            if cyc > 0:
                ham_tot += 1
                if min_pos is None or cyc < min_pos:
                    min_pos = cyc
            # Check H*-connectedness (Hamilton-connected if non-bipartite, Hamilton-laceable if bipartite).
            colors = bipartition_colors(adj)
            if colors is None:
                is_hstar = all(paths[u] > 0 for u in range(1, n))
            else:
                c0 = colors[0]
                is_hstar = all(paths[u] > 0 for u in range(1, n) if colors[u] != c0)
            if not is_hstar:
                hstar_exceptions.append((n, d, cyc, is_cay))

            if n == 15:
                n15_dge3_total += 1
                if d == 4:
                    n15_d4_count += 1
                elif d == 6:
                    n15_d6_count += 1
                    if is_cay:
                        n15_d6_cayley_count += 1
                elif d >= 8:
                    n15_dge8_count += 1
                if d >= 6:
                    n15_dense_count += 1
                    if n15_dense_min is None or cyc < n15_dense_min:
                        n15_dense_min = cyc
                    if is_cay and d >= 8:
                        n15_dge8_cayley_count += 1
                        if n15_dge8_cayley_min is None or cyc < n15_dge8_cayley_min:
                            n15_dge8_cayley_min = cyc
        # Assert per-order OEIS A006799 (VT), A006800 (connected VT), A185959 (Cayley).
        assert (len(all_vt), conn_n, len(cay_graphs)) == OEIS_PER_ORDER[n]
        if min_pos is not None:
            min_pos_by_n[n] = min_pos

    assert hstar_exceptions == [(10, 3, 0, False)]
    assert n15_d4_count + n15_d6_count + n15_dge8_count == n15_dge3_total == 43
    return {
        'groups_total': groups_total,
        'vt_tot': vt_tot,
        'conn_tot': conn_tot,
        'cay_tot': cay_tot,
        'noncay_tot': noncay_tot,
        'ham_tot': ham_tot,
        'eligible_dge3_total': eligible_dge3_total,
        'min_pos_by_n': min_pos_by_n,
        'n15_dge3_total': n15_dge3_total,
        'n15_d4_count': n15_d4_count,
        'n15_d6_count': n15_d6_count,
        'n15_d6_cayley_count': n15_d6_cayley_count,
        'n15_dge8_count': n15_dge8_count,
        'n15_dense_count': n15_dense_count,
        'n15_dense_min': n15_dense_min,
        'n15_dge8_cayley_count': n15_dge8_cayley_count,
        'n15_dge8_cayley_min': n15_dge8_cayley_min,
    }


def verify_named_circulants_n15():
    """Verify each of the 6 connected 4-regular Cayley circulants at n = 15 individually by generator pair."""
    named = {}
    for a, b in [(1, 2), (3, 5), (1, 5), (1, 6), (1, 4), (1, 3)]:
        adj = [0] * 15
        for u in range(15):
            for s in (a, 15 - a, b, 15 - b):
                adj[u] |= 1 << ((u + s) % 15)
        assert all(r.bit_count() == 4 for r in adj) and is_connected(adj)
        cyc, _ = count_ham_cycles_and_paths_hk(adj)
        named[(a, b)] = cyc
    return named


def verify_small_extremizers():
    """Verify exact Hamiltonian cycle counts for M_8, GP(5,1) vs M_10, and GP(7,1) vs M_14."""
    m8_cyc, _ = count_ham_cycles_and_paths_hk(build_mobius_ladder(8))
    m10_cyc, _ = count_ham_cycles_and_paths_hk(build_mobius_ladder(10))
    gp51_cyc, _ = count_ham_cycles_and_paths_hk(build_gp(5, 1))
    m14_cyc, _ = count_ham_cycles_and_paths_hk(build_mobius_ladder(14))
    gp71_cyc, _ = count_ham_cycles_and_paths_hk(build_gp(7, 1))
    return m8_cyc, gp51_cyc, m10_cyc, gp71_cyc, m14_cyc


def verify_lp_d4_orbits(lp_adj):
    """Count paths for all six neighbor pairs by adjacency in L(P_10) minus 0."""
    nbrs0 = [v for v in range(15) if (lp_adj[0] >> v) & 1]
    assert len(nbrs0) == 4
    rem_nodes = [v for v in range(15) if v != 0]
    remap = {v: i for i, v in enumerate(rem_nodes)}
    sub = [0] * 14
    for u in rem_nodes:
        iu = remap[u]
        for v in rem_nodes:
            if (lp_adj[u] >> v) & 1:
                sub[iu] |= 1 << remap[v]

    adj_counts = []
    nonadj_counts = []
    full = (1 << 14) - 1
    for a, b in combinations(nbrs0, 2):
        ia, ib = remap[a], remap[b]
        dp = {1 << ia: {ia: 1}}
        for _ in range(13):
            ndp = {}
            for mask, mp in dp.items():
                unv = full ^ mask
                for u, cnt in mp.items():
                    nxt = sub[u] & unv
                    while nxt:
                        lb = nxt & -nxt
                        w = lb.bit_length() - 1
                        nm = mask | lb
                        row = ndp.get(nm)
                        if row is None:
                            ndp[nm] = {w: cnt}
                        else:
                            row[w] = row.get(w, 0) + cnt
                        nxt ^= lb
            dp = ndp
        c = dp.get(full, {}).get(ib, 0)
        if (lp_adj[a] >> b) & 1:
            adj_counts.append(c)
        else:
            nonadj_counts.append(c)
    assert adj_counts == [32, 32]
    assert nonadj_counts == [24, 24, 24, 24]
    return sum(adj_counts) + sum(nonadj_counts)


def main():
    em = Emitter()

    def emit(key, val, fmt=None):
        em.emit(key, val, fmt=fmt)

    # 1. Same-endpoint caps and Zarankiewicz z(5,5;3,3) = 20
    s3, s4 = verify_same_endpoint_caps()
    emit('s_elem_3', s3)
    emit('s_elem_4', s4)
    z55, z55_checked = verify_zarankiewicz_55_33()
    emit('z55_val', z55)
    emit('z55_checked', z55_checked)
    emit('b5_zarank_cap', 5 + z55)

    # 2. Envelope sweep 3 <= n <= 2500
    orders_checked = 0
    first_bnew_gt_babai = None
    first_devos_gt_babai = None
    devos_below_53 = 0
    eq_points_new = []
    eq_points_devos = []

    for n in range(3, 2501):
        orders_checked += 1
        bb = babai_bound(n)
        bd = b_devos(n)
        bn = b_new(n)
        assert bn >= bb and bn >= bd
        assert 3 * (bn ** 5) >= 5 * (n ** 3)
        assert 4 * (bd ** 5) >= 3 * (n ** 3)
        if bn > bb and first_bnew_gt_babai is None:
            first_bnew_gt_babai = n
        if bd > bb and first_devos_gt_babai is None:
            first_devos_gt_babai = n
        if 3 * (bd ** 5) < 5 * (n ** 3):
            devos_below_53 += 1
        if 3 * (bn ** 5) == 5 * (n ** 3):
            eq_points_new.append((n, bn, 5))
        if 4 * (bd ** 5) == 3 * (n ** 3):
            eq_points_devos.append((n, bd, 3))

    assert first_bnew_gt_babai == 64
    assert first_devos_gt_babai == 445
    assert eq_points_new == [(1125, 75, 5)]
    assert eq_points_devos == [(432, 36, 3)]

    eq_n_val, eq_t_val, eq_k_val = eq_points_new[0]
    dev_eq_n, dev_eq_t, _ = eq_points_devos[0]

    # Exact crossover between 3 c^5 >= 5 n^3 and Ma-Zhao (2025) 25 c^8 >= n^5:
    # (5/3)^(1/5) n^(3/5) > 25^(-1/8) n^(5/8) <=> n < 5^18 / 3^8.
    mz25_cross_n = (5 ** 18) // (3 ** 8)
    assert mz25_cross_n == 581420098
    emit('mz25_cross_n', mz25_cross_n)

    # Exact crossover against Ma-Zhao (2025) continuous relaxation over real m > 0 of
    # the un-coarsened transversal sqrt(10) m^(3/2) + (3/2) m:
    # (5/3)^(1/5) n^(3/5) > min_{m > 0 real} max(sqrt(mn), n / (sqrt(10) m^(3/2) + 3m/2))
    # <=> u^2 - sqrt(10)*(5/3)^(4/5)*u - (3/2)*(5/3)^(3/5) < 0 where u = n^(1/10).
    getcontext().prec = 50
    ratio_53 = Decimal(5) / Decimal(3)
    coef_b = Decimal(10).sqrt() * (ratio_53 ** (Decimal(4) / Decimal(5)))
    coef_c = (Decimal(3) / Decimal(2)) * (ratio_53 ** (Decimal(3) / Decimal(5)))
    u_pos = (coef_b + (coef_b * coef_b + Decimal(4) * coef_c).sqrt()) / Decimal(2)
    mz25_exact_cross_n = int(u_pos ** 10)
    assert mz25_exact_cross_n == 13226845
    emit('mz25_exact_cross_n', mz25_exact_cross_n)

    reversal_n, reversal_t = discrete_reversal()
    emit('mz25_disc_rev_n', reversal_n)
    emit('mz25_disc_rev_t', reversal_t)
    em.check('first_discrete_reversal', (reversal_n, reversal_t) == (43033249, 43514))
    floor_n, floor_t = discrete_reversal(mode='one_hit_floor')
    emit('mz25_disc_rev_floor_n', floor_n)
    emit('mz25_disc_rev_floor_t', floor_t)
    em.check('first_discrete_reversal_integer_cut',
             (floor_n, floor_t) == (42951325, 43473))
    lifted = b_new(eq_n_val, cap_five=5 + z55)
    emit('bnew_z55_1125', lifted)
    em.check('lifted_zarankiewicz_envelope', eq_t_val == 75 and lifted == 83)
    # For m >= 4, sqrt(10) + 3/4 < 4. At m = 3 use the elementary cap.
    # Then 2n <= 4 c m^(3/2) and mn <= c^2 imply n^5 <= 4 c^8.
    em.check('two_hit_cut_constant',
             10 * 4**2 < (4**2 - 3)**2 and s3 == 9 and s3**2 <= 4**2 * 3**3)

    emit('orders_checked_count', orders_checked)
    emit('bnew_cross', first_bnew_gt_babai)
    emit('devos_cross', first_devos_gt_babai)
    emit('cross_ratio', round(first_devos_gt_babai / first_bnew_gt_babai, 2), fmt='0.2f')
    emit('devos_below_count', devos_below_53)
    emit('eq_n', eq_n_val)
    emit('eq_t', eq_t_val)
    emit('eq_k', eq_k_val)
    emit('eq_prod', 3 * (eq_t_val ** 5))
    emit('devos_eq_n', dev_eq_n)
    emit('devos_eq_t', dev_eq_t)
    emit('devos_eq_prod', 4 * (dev_eq_t ** 5))
    emit('pet_3c5', 3 * (9 ** 5))
    emit('n1000_3b5', 3 * (b_new(1000) ** 5))
    emit('n2500_3b5', 3 * (b_new(2500) ** 5))
    emit('n2500_5n3', 5 * (2500 ** 3))

    for n in (10, 28, 63, 64, 84, 86, 415, 432, 444, 445, 1000, 1125, 1366, 2500):
        emit(f'babai_{n}', babai_bound(n))
        emit(f'devos_{n}', b_devos(n))
        emit(f'bnew_{n}', b_new(n))

    # 3. Clique-replacement witnesses + Coxeter spanning 2-factor profile
    kb14_v, g17_cyc, g26_cyc = verify_healing_witnesses()
    cox_2f = verify_coxeter_2factors()
    emit('kb14_verts', kb14_v)
    emit('g17_healed_cyc', g17_cyc)
    emit('g26_healed_cyc', g26_cyc)
    emit('coxeter_2factors', cox_2f)

    # 4. S_5 involutions, GP congruences and parameter counts
    invs, trans, dtrans = verify_s5_involutions()
    emit('s5_involutions', invs)
    emit('s5_transpositions', trans)
    emit('s5_double_transpositions', dtrans)
    gp_total, gp_vt, gp_nonham = verify_gp_collision_census()
    emit('gp_pairs_total', gp_total)
    emit('gp_vt_pairs', gp_vt)
    emit('gp_nonham_pairs', gp_nonham)

    # 5. All 6 non-Cayley VT profiles (n <= 15) + path counts by neighbor pair on L(P_10)
    noncay = build_noncayley_vt_le15()
    nc_stats = {}
    for name, n, adj in noncay:
        cyc, paths = count_ham_cycles_and_paths_hk(adj)
        min_p = min(paths.values())
        nc_stats[name] = (cyc, min_p)
        if name == 'lp':
            d4_tot = verify_lp_d4_orbits(adj)
            assert d4_tot == cyc

    lp_cyc, lp_minp = nc_stats['lp']
    emit('lp_cycles', lp_cyc)
    emit('lp_min_paths', lp_minp)
    emit('lk5_cycles', nc_stats['lk5'][0])
    emit('lk5_min_paths', nc_stats['lk5'][1])
    emit('kg62_cycles', nc_stats['kg62'][0])
    emit('kg62_min_paths', nc_stats['kg62'][1])
    emit('lk6_cycles', nc_stats['lk6'][0])
    emit('lk6_min_paths', nc_stats['lk6'][1])
    emit('comp_lp_cycles', nc_stats['comp_lp'][0])
    emit('comp_lp_min_paths', nc_stats['comp_lp'][1])

    # 6. Individual named 4-regular Cayley circulants at n = 15 (NO sorting!)
    circ_counts = verify_named_circulants_n15()
    assert circ_counts[(1, 2)] == 325
    assert circ_counts[(3, 5)] == 390
    assert circ_counts[(1, 5)] == 397
    assert circ_counts[(1, 6)] == 561
    assert circ_counts[(1, 4)] == 568
    assert circ_counts[(1, 3)] == 866
    emit('ci15_12', circ_counts[(1, 2)])
    emit('ci15_35', circ_counts[(3, 5)])
    emit('ci15_15', circ_counts[(1, 5)])
    emit('ci15_16', circ_counts[(1, 6)])
    emit('ci15_14', circ_counts[(1, 4)])
    emit('ci15_13', circ_counts[(1, 3)])
    ratio_exact = circ_counts[(1, 2)] / lp_cyc
    emit('n15_runner_ratio', ratio_exact, fmt='0.5f')
    emit('n15_runner_ratio_short', round(ratio_exact, 2), fmt='0.2f')

    # 7. Exact small-order extremizers (confirming GP(5,1)=5 vs M_10=8 and GP(7,1)=7 vs M_14=10)
    m8_cyc, gp51_cyc, m10_cyc, gp71_cyc, m14_cyc = verify_small_extremizers()
    assert (m8_cyc, gp51_cyc, m10_cyc, gp71_cyc, m14_cyc) == (5, 5, 8, 7, 10)
    emit('m8_cycles', m8_cyc)
    emit('gp51_cycles', gp51_cyc)
    emit('m10_cycles', m10_cyc)
    emit('gp71_cycles', gp71_cyc)
    emit('m14_cycles', m14_cyc)

    # 8. Complete exhaustive 1 <= n <= 15 VT census (28 groups, 269 graphs, 214 connected d >= 3)
    census = verify_complete_census_1_to_15(noncay)
    assert census['groups_total'] == 28
    assert census['eligible_dge3_total'] == 214
    assert (
        census['vt_tot'],
        census['conn_tot'],
        census['cay_tot'],
        census['noncay_tot'],
        census['ham_tot'],
    ) == (269, 229, 263, 6, 226)
    assert census['min_pos_by_n'] == {
        4: 3, 5: 12, 6: 3, 7: 23, 8: 5, 9: 41,
        10: 5, 11: 79, 12: 3, 13: 158, 14: 7, 15: 160,
    }
    assert (census['n15_d4_count'], census['n15_d6_count'], census['n15_dge8_count']) == (7, 12, 24)
    assert census['n15_d6_cayley_count'] == 11
    assert census['n15_dge3_total'] == 43
    assert census['n15_dense_count'] == 36
    assert census['n15_dense_min'] == 115185
    assert census['n15_dge8_cayley_count'] == 22
    assert census['n15_dge8_cayley_min'] == 9318240

    for n in (7, 9, 11, 13):
        emit(f'min_pos_{n}', census['min_pos_by_n'][n])
    emit('groups_le15_count', census['groups_total'])
    emit('eligible_dge3_total', census['eligible_dge3_total'])
    emit('vt_total', census['vt_tot'])
    emit('conn_vt_total', census['conn_tot'])
    emit('cayley_total', census['cay_tot'])
    emit('noncayley_total', census['noncay_tot'])
    emit('conn_ham_total', census['ham_tot'])
    emit('n15_dge3_count', census['n15_dge3_total'])
    emit('n15_d4_count', census['n15_d4_count'])
    emit('n15_d6_count', census['n15_d6_count'])
    emit('n15_d6_cayley_count', census['n15_d6_cayley_count'])
    emit('n15_dge8_count', census['n15_dge8_count'])
    emit('n15_dense_count', census['n15_dense_count'])
    emit('n15_dense_min_cycles', census['n15_dense_min'])
    emit('n15_dge8_cayley_count', census['n15_dge8_cayley_count'])
    emit('n15_dge8_cayley_min', census['n15_dge8_cayley_min'])

    # 9. K_15 exact formula and SWAR overflow bounds
    emit('k15_cycles', math.factorial(14) // 2)
    emit('k15_paths', math.factorial(13))
    emit('fact6', math.factorial(6))
    emit('fact7', math.factorial(7))
    emit('fact8', math.factorial(8))
    emit('u16_max', (1 << 16) - 1)

    em.check('same_endpoint_caps', s3 == 9 and s4 == 18)
    em.check('zarankiewicz_z55_33', z55 == 20 and z55_checked == 12650)
    em.check(
        'envelope_crossovers',
        first_bnew_gt_babai == 64 and first_devos_gt_babai == 445
        and mz25_cross_n == 581420098 and mz25_exact_cross_n == 13226845,
    )
    em.check('unique_equality_1125', eq_points_new == [(1125, 75, 5)])
    em.check('healing_witnesses_and_coxeter', kb14_v == 70 and g17_cyc == 68 and g26_cyc == 130 and cox_2f == 84)
    em.check('s5_and_gp_collision', invs == 25 and
             (gp_total, gp_vt, gp_nonham) == (49, 20, 3))
    em.check('named_circulants_and_extremizers',
             circ_counts == {(1, 2): 325, (3, 5): 390, (1, 5): 397, (1, 6): 561, (1, 4): 568, (1, 3): 866}
             and (m8_cyc, gp51_cyc, m10_cyc, gp71_cyc, m14_cyc) == (5, 5, 8, 7, 10))
    em.check('complete_exhaustive_census_1_to_15',
             census['groups_total'] == 28 and census['eligible_dge3_total'] == 214
             and census['vt_tot'] == 269 and census['n15_dge3_total'] == 43
             and (census['n15_d4_count'], census['n15_d6_count'], census['n15_dge8_count']) == (7, 12, 24)
             and census['n15_dense_count'] == 36 and census['n15_dense_min'] == 115185
             and census['n15_dge8_cayley_count'] == 22 and census['n15_dge8_cayley_min'] == 9318240)
    em.save()
    print('ALL CHECKS PASSED')


if __name__ == '__main__':
    main()
