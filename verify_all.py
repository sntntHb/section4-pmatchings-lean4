#!/usr/bin/env python3
"""
Independent pure-stdlib verifier for FORM-21120 (arXiv:1805.03334) OP-1 and OP-4
across all four Section-4 P-matching classes:
  - cnbr matching (beta_cn)
  - onbr matching (beta_on)
  - edge-irredundant matching (beta_eIR)
  - vertex-irredundant matching (beta_vIR)
as well as classical matching (beta_1) and induced matching (beta_*).

No external packages required; runs on Python 3.8+ standard library.
"""

from itertools import combinations
import sys


def all_matchings_bitmask(n, adj_mask):
    """Return list of all matchings as tuples of (u, v, pair_mask)."""
    edges = []
    for u in range(n):
        nbrs = adj_mask[u]
        for v in range(u + 1, n):
            if (nbrs >> v) & 1:
                edges.append((u, v, (1 << u) | (1 << v)))

    res = [[]]

    def backtrack(start_idx, used_mask, cur):
        for i in range(start_idx, len(edges)):
            u, v, pm = edges[i]
            if (used_mask & pm) == 0:
                cur.append((u, v, pm))
                res.append(list(cur))
                backtrack(i + 1, used_mask | pm, cur)
                cur.pop()

    backtrack(0, 0, [])
    return res


def is_induced_matching(adj_mask, M):
    for i in range(len(M)):
        u1, v1, _ = M[i]
        m1 = adj_mask[u1] | adj_mask[v1]
        for j in range(i + 1, len(M)):
            _, _, pm2 = M[j]
            if m1 & pm2:
                return False
    return True


def is_cnbr_matching(n, closed_mask, M):
    for i in range(len(M)):
        _, _, pm1 = M[i]
        for j in range(i + 1, len(M)):
            need = pm1 | M[j][2]
            for w in range(n):
                if (closed_mask[w] & need) == need:
                    return False
    return True


def is_onbr_matching(n, adj_mask, M):
    for i in range(len(M)):
        _, _, pm1 = M[i]
        for j in range(i + 1, len(M)):
            need = pm1 | M[j][2]
            for w in range(n):
                if (adj_mask[w] & need) == need:
                    return False
    return True


def is_eir_matching(n, adj_mask, M):
    if not M:
        return True
    vmask = 0
    for _, _, pm in M:
        vmask |= pm
    full_mask = (1 << n) - 1
    out_mask = full_mask ^ vmask
    for _, _, pm in M:
        ok = False
        tmp = out_mask
        while tmp:
            lsb = tmp & -tmp
            w = lsb.bit_length() - 1
            if adj_mask[w] & pm:
                ok = True
                break
            tmp ^= lsb
        if not ok:
            return False
    return True


def is_vir_matching(n, adj_mask, M):
    if not M:
        return True
    vmask = 0
    for _, _, pm in M:
        vmask |= pm
    full_mask = (1 << n) - 1
    out_mask = full_mask ^ vmask
    for u, v, _ in M:
        um = 1 << u
        vm = 1 << v
        ok = False
        tmp = out_mask
        while tmp:
            lsb = tmp & -tmp
            w = lsb.bit_length() - 1
            inter = adj_mask[w] & vmask
            if inter == um or inter == vm:
                ok = True
                break
            tmp ^= lsb
        if not ok:
            return False
    return True


def compute_all_betas(n, edges):
    adj_mask = [0] * n
    for u, v in edges:
        if u != v:
            adj_mask[u] |= (1 << v)
            adj_mask[v] |= (1 << u)
    closed_mask = [adj_mask[w] | (1 << w) for w in range(n)]
    matchings = all_matchings_bitmask(n, adj_mask)
    return {
        "b1": max(len(M) for M in matchings),
        "b_star": max(len(M) for M in matchings if is_induced_matching(adj_mask, M)),
        "cn": max(len(M) for M in matchings if is_cnbr_matching(n, closed_mask, M)),
        "on": max(len(M) for M in matchings if is_onbr_matching(n, adj_mask, M)),
        "eIR": max(len(M) for M in matchings if is_eir_matching(n, adj_mask, M)),
        "vIR": max(len(M) for M in matchings if is_vir_matching(n, adj_mask, M)),
    }


def complement_edges(n, edges):
    eset = {(min(u, v), max(u, v)) for u, v in edges if u != v}
    comp = []
    for u in range(n):
        for v in range(u + 1, n):
            if (u, v) not in eset:
                comp.append((u, v))
    return comp


def verify_matching_predicate(n, edges, M_pairs, kind):
    adj_mask = [0] * n
    for u, v in edges:
        assert u != v
        adj_mask[u] |= (1 << v)
        adj_mask[v] |= (1 << u)
    seen = set()
    M = []
    for u, v in M_pairs:
        assert (adj_mask[u] >> v) & 1, f"Non-edge ({u},{v}) in matching"
        assert u not in seen and v not in seen, "Vertices not disjoint"
        seen.add(u)
        seen.add(v)
        M.append((u, v, (1 << u) | (1 << v)))
    if kind == "cn":
        closed_mask = [adj_mask[w] | (1 << w) for w in range(n)]
        return is_cnbr_matching(n, closed_mask, M)
    if kind == "on":
        return is_onbr_matching(n, adj_mask, M)
    if kind == "eIR":
        return is_eir_matching(n, adj_mask, M)
    if kind == "vIR":
        return is_vir_matching(n, adj_mask, M)
    if kind == "b_star":
        return is_induced_matching(adj_mask, M)
    raise ValueError(kind)


# --- Explicit Witness Constructions ---

def complete_graph(n):
    return [(u, v) for u in range(n) for v in range(u + 1, n)]


def witness_cn_on(n):
    """W_n achieving beta_cn = beta_on = floor(n/2) in both G and G^c for n >= 4."""
    assert n >= 4
    if n == 4:
        return [(0, 1), (1, 2), (2, 3)]  # P_4
    if n == 5:
        return [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]  # C_5
    m = n // 2
    edges = []
    for i in range(m):
        for j in range(m):
            if i != j:
                edges.append((i, m + j))
    if n % 2 == 1:
        v_star = 2 * m
        for i in range(m):
            edges.append((i, v_star))
    return edges


def witness_eir(n):
    """E_n achieving beta_eIR = floor((n-1)/2) in both G and G^c for n >= 4."""
    assert n >= 4
    if n == 4:
        return [(0, 1), (1, 2), (2, 3)]  # P_4
    k = (n - 1) // 2
    edges = []
    for i in range(k):
        edges.append((2 * i, 2 * i + 1))
        edges.append((2 * k, 2 * i))
    return edges


def vir_sym_witness(a, b, n):
    """Family 1: 2 <= a <= b and a + 3*b - 2 <= n."""
    assert 2 <= a <= b and a + 3 * b - 2 <= n
    X = [0, 1]
    Y = [2, 3]
    S = list(range(4, 2 * a + 2))            # length 2a - 2
    R2 = list(range(2 * a + 2, 2 * b + 2))   # length 2b - 2a
    U1 = list(range(2 * b + 2, 2 * b + a))   # length a - 2
    U2 = list(range(2 * b + a, 3 * b + a - 2))  # length b - 2

    M = [(Y[0], S[0]), (Y[1], S[1])]
    for j in range(1, a - 1):
        M.append((S[2 * j], S[2 * j + 1]))

    if a == 2:
        Mp = [(X[0], S[0]), (X[1], S[1])]
    else:
        Mp = [(X[0], S[2]), (X[1], S[2 * a - 3]), (S[0], S[1])]
        for j in range(1, a - 2):
            Mp.append((S[2 * j + 1], S[2 * j + 2]))
    for j in range(0, len(R2), 2):
        Mp.append((R2[j], R2[j + 1]))
    assert len(M) == a and len(Mp) == b

    edges = set()
    def add_e(u, v):
        if u != v:
            edges.add((min(u, v), max(u, v)))

    for u, v in M:
        add_e(u, v)
    for y in Y:
        for v in S + R2:
            add_e(y, v)
    add_e(X[0], Y[0])
    add_e(X[1], Y[1])
    for t, u1 in enumerate(U1):
        add_e(u1, S[2 * (t + 1)])
    target_pool = X + S + R2
    for t, u2 in enumerate(U2):
        miss = Mp[t + 2][0]
        for v in target_pool:
            if v != miss:
                add_e(u2, v)
    return sorted(edges), M, Mp


def vir_asym_witness(a, b, n):
    """Family 2: 1 <= a <= b and max(3*a + b, 3*b) <= n."""
    assert 1 <= a <= b and 3 * a + b <= n and 3 * b <= n
    S = list(range(0, 2 * a))
    X = list(range(2 * a, 3 * a))
    r2_len = max(0, 2 * b - 3 * a)
    R2 = list(range(3 * a, 3 * a + r2_len))
    U2 = list(range(3 * a + r2_len, 3 * a + r2_len + b))

    M = [(S[2 * i], S[2 * i + 1]) for i in range(a)]
    Mp = [(X[i], S[2 * i + 1]) for i in range(a)]
    pool = [S[2 * i] for i in range(a)] + R2
    for k in range(b - a):
        Mp.append((pool[2 * k], pool[2 * k + 1]))
    assert len(M) == a and len(Mp) == b

    edges = set()
    def add_e(u, v):
        if u != v:
            edges.add((min(u, v), max(u, v)))

    for u, v in M:
        add_e(u, v)
    for i in range(a):
        add_e(X[i], S[2 * i])
    vm_comp = S + X + R2
    for j, u2 in enumerate(U2):
        miss = Mp[j][0]
        for v in vm_comp:
            if v != miss:
                add_e(u2, v)
    return sorted(edges), M, Mp


def vir_max_sum_formula(n):
    if n <= 2:
        return 0
    if n == 3:
        return 1
    if n <= 5:
        return 2
    asym = (n // 3) + ((n - (n // 3)) // 3)
    sym = ((n + 2) // 4) + ((n + 3) // 4)
    return max(asym, sym)


def vir_max_prod_formula(n):
    if n <= 3:
        return 0
    if n <= 5:
        return 1
    sym = ((n + 2) // 4) * ((n + 3) // 4)
    best = sym
    for d in range(3):
        b = (n // 3) - d
        if b >= 0:
            a = min(b, (n - b) // 3)
            best = max(best, a * b)
    return best


def is_vir_feasible(a, b, n):
    if a > b:
        a, b = b, a
    if a == 0:
        return 3 * b <= n
    if n < 4:
        return False
    return (3 * a + b <= n and 3 * b <= n) or (a >= 2 and a + 3 * b - 2 <= n)


# --- Tests ---

def run_exhaustive_small_n():
    print("[1/4] Running exhaustive verification over all labeled simple graphs for n = 0..6...")
    # Theoretical NG bounds per n:
    # format: (min_sum, max_sum, min_prod, max_prod)
    total_graphs = 0
    for n in range(0, 7):
        pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
        m_all = len(pairs)
        total_for_n = 1 << m_all
        total_graphs += total_for_n
        obs = {k: {"sum_min": 10**9, "sum_max": -1, "prod_min": 10**9, "prod_max": -1}
               for k in ("cn", "on", "eIR", "vIR")}
        vir_pairs_seen = set()

        for mask in range(total_for_n):
            edges = [pairs[i] for i in range(m_all) if (mask >> i) & 1]
            comp = [pairs[i] for i in range(m_all) if not ((mask >> i) & 1)]
            bG = compute_all_betas(n, edges)
            bGc = compute_all_betas(n, comp)

            # Check OP-1 universal chain bounds
            assert bG["cn"] <= bG["on"] <= bG["b1"] <= n // 2
            assert bG["vIR"] <= bG["eIR"] <= bG["b1"]
            assert bG["b_star"] <= bG["b1"]
            if n >= 1:
                assert 2 * bG["eIR"] + 1 <= n
            assert 3 * bG["vIR"] <= n

            vir_pairs_seen.add((bG["vIR"], bGc["vIR"]))

            for k in ("cn", "on", "eIR", "vIR"):
                s = bG[k] + bGc[k]
                p = bG[k] * bGc[k]
                if s < obs[k]["sum_min"]:
                    obs[k]["sum_min"] = s
                if s > obs[k]["sum_max"]:
                    obs[k]["sum_max"] = s
                if p < obs[k]["prod_min"]:
                    obs[k]["prod_min"] = p
                if p > obs[k]["prod_max"]:
                    obs[k]["prod_max"] = p

        # Expected cn/on:
        exp_cn = {
            0: (0, 0, 0, 0),
            1: (0, 0, 0, 0),
            2: (1, 1, 0, 0),
            3: (1, 2, 0, 1),
            4: (1, 4, 0, 4),
            5: (1, 4, 0, 4),
            6: (1, 6, 0, 9),
        }[n]
        exp_on = {
            0: (0, 0, 0, 0),
            1: (0, 0, 0, 0),
            2: (1, 1, 0, 0),
            3: (1, 2, 0, 1),
            4: (2, 4, 0, 4),  # sporadic lower sum = 2 at n = 4!
            5: (1, 4, 0, 4),
            6: (1, 6, 0, 9),
        }[n]
        exp_eir = {
            0: (0, 0, 0, 0),
            1: (0, 0, 0, 0),
            2: (0, 0, 0, 0),
            3: (1, 1, 0, 0),
            4: (1, 2, 0, 1),
            5: (2, 4, 0, 4),
            6: (2, 4, 0, 4),
        }[n]
        exp_vir = {
            0: (0, 0, 0, 0),
            1: (0, 0, 0, 0),
            2: (0, 0, 0, 0),
            3: (0, 1, 0, 0),
            4: (0, 2, 0, 1),
            5: (0, 2, 0, 1),
            6: (0, 4, 0, 4),
        }[n]

        assert (obs["cn"]["sum_min"], obs["cn"]["sum_max"], obs["cn"]["prod_min"], obs["cn"]["prod_max"]) == exp_cn
        assert (obs["on"]["sum_min"], obs["on"]["sum_max"], obs["on"]["prod_min"], obs["on"]["prod_max"]) == exp_on
        assert (obs["eIR"]["sum_min"], obs["eIR"]["sum_max"], obs["eIR"]["prod_min"], obs["eIR"]["prod_max"]) == exp_eir
        assert (obs["vIR"]["sum_min"], obs["vIR"]["sum_max"], obs["vIR"]["prod_min"], obs["vIR"]["prod_max"]) == exp_vir
        assert obs["vIR"]["sum_max"] == vir_max_sum_formula(n)
        assert obs["vIR"]["prod_max"] == vir_max_prod_formula(n)

        # Verify downward closure (existence of G with beta_vIR(G) >= a and beta_vIR(G^c) >= b)
        # matches the exact Feasible Region Theorem for vIR!
        downward_pairs = {(x, y) for ga, gb in vir_pairs_seen for x in range(ga + 1) for y in range(gb + 1)}
        for a, b in downward_pairs:
            assert is_vir_feasible(a, b, n), f"Infeasible vIR pair {(a, b)} realized (>=) at n={n}"
        for a in range(n + 1):
            for b in range(n + 1):
                if is_vir_feasible(a, b, n):
                    assert (a, b) in downward_pairs, f"Feasible vIR pair {(a, b)} NOT realized (>=) at n={n}"

        print(f"      n={n} ({total_for_n:5d} graphs): OK | cn={exp_cn} on={exp_on} eIR={exp_eir} vIR={exp_vir}")
    assert total_graphs == 33868
    print(f"      Verified all {total_graphs} labeled graphs on n=0..6.")


def run_witness_verifications():
    print("[2/4] Verifying infinite witness families...")
    # W_n for n = 4..30
    for n in range(4, 31):
        m = n // 2
        G = witness_cn_on(n)
        Gc = complement_edges(n, G)
        if n == 4:
            M = [(0, 1), (2, 3)]
            Mp = [(0, 2), (1, 3)]
        elif n == 5:
            M = [(0, 1), (2, 3)]
            Mp = [(0, 2), (1, 3)]
        else:
            M = [(i, m + ((i + 1) % m)) for i in range(m)]
            Mp = [(i, m + i) for i in range(m)]
        assert len(M) == m and len(Mp) == m
        assert verify_matching_predicate(n, G, M, "cn")
        assert verify_matching_predicate(n, G, M, "on")
        assert verify_matching_predicate(n, Gc, Mp, "cn")
        assert verify_matching_predicate(n, Gc, Mp, "on")

    # E_n for n = 4..30
    for n in range(4, 31):
        k = (n - 1) // 2
        G = witness_eir(n)
        Gc = complement_edges(n, G)
        if n == 4:
            M = [(0, 1)]
            Mp = [(0, 2)]
        else:
            M = [(2 * i, 2 * i + 1) for i in range(k)]
            Mp = [(2 * i, 2 * ((i + 1) % k) + 1) for i in range(k)]
        assert len(M) == k and len(Mp) == k
        assert verify_matching_predicate(n, G, M, "eIR")
        assert verify_matching_predicate(n, Gc, Mp, "eIR")

    # vIR Family 1 (symmetric) and Family 2 (asymmetric)
    sym_checked = 0
    for b in range(2, 14):
        for a in range(2, b + 1):
            n = a + 3 * b - 2
            G, M, Mp = vir_sym_witness(a, b, n)
            Gc = complement_edges(n, G)
            assert verify_matching_predicate(n, G, M, "vIR")
            assert verify_matching_predicate(n, Gc, Mp, "vIR")
            sym_checked += 1

    asym_checked = 0
    for b in range(1, 16):
        for a in range(1, b + 1):
            n = max(3 * a + b, 3 * b)
            G, M, Mp = vir_asym_witness(a, b, n)
            Gc = complement_edges(n, G)
            assert verify_matching_predicate(n, G, M, "vIR")
            assert verify_matching_predicate(n, Gc, Mp, "vIR")
            asym_checked += 1

    # Twin-leaf clique separation (beta_vIR = k, beta_* = 1) for k = 2..8
    for k in range(2, 9):
        n = 3 * k
        # 0..k-1 is K_k; vertex i in 0..k-1 has leaves k+2i, k+2i+1
        edges = [(i, j) for i in range(k) for j in range(i + 1, k)]
        M = []
        for i in range(k):
            edges.append((i, k + 2 * i))
            edges.append((i, k + 2 * i + 1))
            M.append((i, k + 2 * i))
        assert verify_matching_predicate(n, edges, M, "vIR")
        # Not induced: M has size k >= 2 and clique edges connect centers!
        assert not verify_matching_predicate(n, edges, M, "b_star")

    print(f"      Verified W_n (n=4..30), E_n (n=4..30), {sym_checked} Family-1 & {asym_checked} Family-2 vIR witnesses, and twin-leaf cliques.")


def run_separation_witnesses():
    print("[3/4] Verifying OP-1 strict separation and incomparability witnesses...")
    cases = [
        ("K2", 2, [(0, 1)], {"b1": 1, "b_star": 1, "cn": 1, "on": 1, "eIR": 0, "vIR": 0}),
        ("K3", 3, complete_graph(3), {"b1": 1, "b_star": 1, "cn": 1, "on": 1, "eIR": 1, "vIR": 0}),
        ("K4", 4, complete_graph(4), {"b1": 2, "b_star": 1, "cn": 1, "on": 2, "eIR": 1, "vIR": 0}),
        ("K5", 5, complete_graph(5), {"b1": 2, "b_star": 1, "cn": 1, "on": 1, "eIR": 2, "vIR": 0}),
        ("C4", 4, [(0, 1), (1, 2), (2, 3), (3, 0)], {"b1": 2, "b_star": 1, "cn": 2, "on": 2, "eIR": 1, "vIR": 1}),
        ("P4", 4, [(0, 1), (1, 2), (2, 3)], {"b1": 2, "b_star": 1, "cn": 2, "on": 2, "eIR": 1, "vIR": 1}),
        ("C5", 5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], {"b1": 2, "b_star": 1, "cn": 2, "on": 2, "eIR": 2, "vIR": 1}),
        ("2K2", 4, [(0, 1), (2, 3)], {"b1": 2, "b_star": 2, "cn": 2, "on": 2, "eIR": 0, "vIR": 0}),
        ("K1+3K2", 7, [(0, i) for i in range(1, 7)] + [(1, 2), (3, 4), (5, 6)],
         {"b1": 3, "b_star": 3, "cn": 1, "on": 2, "eIR": 3, "vIR": 1}),
    ]
    for name, n, edges, expected in cases:
        got = compute_all_betas(n, edges)
        assert got == expected, f"{name}: got {got}, expected {expected}"
        print(f"      {name:8s}: {got}")

    # K1 + 3P3 (n=10): vIR >= 3, on <= 2
    edges_k1_3p3 = [(0, i) for i in range(1, 10)] + [(1, 2), (2, 3), (4, 5), (5, 6), (7, 8), (8, 9)]
    assert verify_matching_predicate(10, edges_k1_3p3, [(1, 2), (4, 5), (7, 8)], "vIR")
    print("      K1+3P3  : verified beta_vIR >= 3 > 2 >= beta_on")


def run_vir_phase_transition_check():
    print("[4/4] Verifying vIR exact closed-form bounds & phase transition up to n = 200...")
    sum_asym_strict_beats_from = None
    prod_asym_strict_beats_from = None
    sum_beats_n = []
    prod_beats_n = []
    for n in range(0, 201):
        feasible = [(a, b) for a in range(n + 1) for b in range(a, n + 1) if is_vir_feasible(a, b, n)]
        bf_sum = max(a + b for a, b in feasible)
        bf_prod = max(a * b for a, b in feasible)
        assert bf_sum == vir_max_sum_formula(n), f"Sum mismatch at n={n}: {bf_sum} vs {vir_max_sum_formula(n)}"
        assert bf_prod == vir_max_prod_formula(n), f"Prod mismatch at n={n}: {bf_prod} vs {vir_max_prod_formula(n)}"

        if n >= 6:
            asym_sum = max((a + b for a, b in feasible if 3 * a + b <= n and 3 * b <= n), default=0)
            sym_sum = max((a + b for a, b in feasible if a >= 2 and a + 3 * b - 2 <= n), default=0)
            asym_prod = max((a * b for a, b in feasible if 3 * a + b <= n and 3 * b <= n), default=0)
            sym_prod = max((a * b for a, b in feasible if a >= 2 and a + 3 * b - 2 <= n), default=0)
            if asym_sum > sym_sum:
                sum_beats_n.append(n)
            else:
                sum_asym_strict_beats_from = n + 1
            if asym_prod > sym_prod:
                prod_beats_n.append(n)
            else:
                prod_asym_strict_beats_from = n + 1

    print(f"      Exact match for brute-force sum & prod over all n=0..200.")
    print(f"      Asymmetric strictly beats symmetric in SUM at n in {sum_beats_n[:10]}... (always for n >= {sum_asym_strict_beats_from})")
    print(f"      Asymmetric strictly beats symmetric in PROD at n in {prod_beats_n[:10]}... (always for n >= {prod_asym_strict_beats_from})")


if __name__ == "__main__":
    run_exhaustive_small_n()
    run_witness_verifications()
    run_separation_witnesses()
    run_vir_phase_transition_check()
    print("ALL VERIFICATION CHECKS PASSED.")
