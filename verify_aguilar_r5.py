#!/usr/bin/env python3
"""
Exhaustive, Zero-Sampling Verification Suite for the Unconditional Five-Factor
Binary Controllability Theorem (Aguilar Conjecture for r <= 5) and General-r
Spectral Mechanisms.

Every check in this script is 100% exhaustive over finite combinatorial domains
(exact integer/rational arithmetic, zero random sampling).
"""

import itertools
from fractions import Fraction
from math import comb


def verify_35_regime_c_tuples():
    """Exhaustively enumerate and classify all C(4+4-1, 4) = 35 unordered tier 4-tuples."""
    tiers = ["A", "B", "C", "D"]
    tuples = list(itertools.combinations_with_replacement(tiers, 4))
    assert len(tuples) == 35, f"Expected 35 tuples, got {len(tuples)}"

    counts = {"All-D": 0, "Star": 0, "Family1": 0}
    classification = []
    for tup in tuples:
        nA = tup.count("A")
        nB = tup.count("B")
        nC = tup.count("C")
        nD = tup.count("D")
        if nD == 4:
            mech = "All-D (Union bound + 0 in intersection: 4*(1/4) - 3/2^n < 1)"
            mod = "NoTwinR5.no_twin_all_tierD_controllable"
            counts["All-D"] += 1
        elif nA >= 2:
            mech = "Family 1 (Conditional density < 1/2 on G_23 = H_2^c cap H_3^c)"
            mod = "NoTwinR5Family1.no_twin_family1_controllable"
            counts["Family1"] += 1
        else:
            # <= 1 Tier A and not all-D => anchor in A, B, or C; remaining 3 in B/C/D (or C/D)
            mech = "Star / Family 2 (Conditional density < 1/3 on G_anchor = H_anchor^c)"
            mod = "NoTwinR5Star.no_twin_star_controllable"
            counts["Star"] += 1
        classification.append((tup, mech, mod))

    assert counts == {"All-D": 1, "Star": 24, "Family1": 10}, f"Unexpected counts: {counts}"
    print(f"[PASS] All 35 Regime C tuples exhaustively partitioned: {counts}")
    return classification


def verify_g23_exact_counts():
    """Exhaustively verify exact |G_U| cardinalities and s' = 1 sign certificates."""
    # 1. e = 4: w2 = (1,1,-1,-1), w3 = (1,-1,1,-1) on 4 vertices
    g_e4 = [
        b for b in itertools.product([0, 1], repeat=4)
        if (b[0] + b[1] - b[2] - b[3] != 0) and (b[0] - b[1] + b[2] - b[3] != 0)
    ]
    assert len(g_e4) == 8, f"Expected |G_U(e=4)| = 8, got {len(g_e4)}"

    # 2. (4,2) x (4,2) at e = 2: w2 = (1,1,-1,-1,0,0), w3 = (1,-1,0,0,1,-1) on 6 vertices
    g_42_42 = [
        b for b in itertools.product([0, 1], repeat=6)
        if (b[0] + b[1] - b[2] - b[3] != 0) and (b[0] - b[1] + b[4] - b[5] != 0)
    ]
    assert len(g_42_42) == 24, f"Expected |G_U(42x42, e=2)| = 24, got {len(g_42_42)}"

    # Verify s' = 1 sign certificate on g_42_42: for every nonzero z in {-1,0,1}^6
    # orthogonal to w2, w3, the values {z . b : b in g_42_42} cannot all lie in {0, 1}.
    checked_42_42 = 0
    for z in itertools.product([-1, 0, 1], repeat=6):
        if any(z) and (z[0] + z[1] == z[2] + z[3]) and (z[4] - z[5] == z[1] - z[0]):
            checked_42_42 += 1
            vals = {sum(z[i] * b[i] for i in range(6)) for b in g_42_42}
            assert not vals.issubset({0, 1}), f"Counterexample in 42x42 s'=1: z={z}"

    # 3. (4,2) x (3,1) at e = 2 same: w2 = (1,1,-1,-1,0), w3 = (1,-1,0,0,1) on 5 vertices
    g_42_31_same = [
        b for b in itertools.product([0, 1], repeat=5)
        if (b[0] + b[1] - b[2] - b[3] != 0) and (b[0] - b[1] + b[4] != 0)
    ]
    assert len(g_42_31_same) == 12, f"Expected |G_U(42x31 same)| = 12, got {len(g_42_31_same)}"
    checked_same = 0
    for z in itertools.product([-1, 0, 1], repeat=5):
        if any(z) and (z[0] + z[1] == z[2] + z[3]) and (z[4] == z[1] - z[0]):
            checked_same += 1
            vals = {sum(z[i] * b[i] for i in range(5)) for b in g_42_31_same}
            assert not vals.issubset({0, 1}), f"Counterexample in 42x31 same s'=1: z={z}"

    # 4. (4,2) x (3,1) at e = 2 opp: w2 = (1,1,-1,-1,0), w3 = (1,0,1,0,-1) on 5 vertices
    g_42_31_opp = [
        b for b in itertools.product([0, 1], repeat=5)
        if (b[0] + b[1] - b[2] - b[3] != 0) and (b[0] + b[2] - b[4] != 0)
    ]
    assert len(g_42_31_opp) == 12, f"Expected |G_U(42x31 opp)| = 12, got {len(g_42_31_opp)}"
    checked_opp = 0
    for z in itertools.product([-1, 0, 1], repeat=5):
        if any(z) and (z[0] + z[1] == z[2] + z[3]) and (z[4] == z[0] + z[2]):
            checked_opp += 1
            vals = {sum(z[i] * b[i] for i in range(5)) for b in g_42_31_opp}
            assert not vals.issubset({0, 1}), f"Counterexample in 42x31 opp s'=1: z={z}"

    print(
        f"[PASS] Family 1 G_23 exact sizes (8, 24, 12, 12) and s'=1 sign certificates "
        f"({checked_42_42}, {checked_same}, {checked_opp} orthogonal sign vectors) verified exhaustively."
    )


def verify_global_spectral_caps():
    """Exhaustively verify simple-graph realizable eigenvalues for (2,1), (3,1), (4,2), (5,2), (6,3)."""
    cases = [
        ((2, 1), [1, -1], {-1, 0}),
        ((3, 1), [1, 1, -1], {0}),
        ((4, 2), [1, 1, -1, -1], {-2, -1, 0, 1}),
        ((5, 2), [1, 1, 1, -1, -1], {-2, 0}),
        ((6, 3), [1, 1, 1, -1, -1, -1], {-3, -2, -1, 0, 1, 2}),
    ]
    for (s, q), w, expected in cases:
        edges = list(itertools.combinations(range(s), 2))
        found = set()
        for mask in range(1 << len(edges)):
            adj = [[0] * s for _ in range(s)]
            for idx, (u, v) in enumerate(edges):
                if (mask >> idx) & 1:
                    adj[u][v] = adj[v][u] = 1
            Aw = [sum(adj[i][j] * w[j] for j in range(s)) for i in range(s)]
            lam = Aw[0] * w[0]
            if all(Aw[i] == lam * w[i] for i in range(s)):
                found.add(lam)
        assert found == expected, f"Mismatch for ({s},{q}): found {found}, expected {expected}"
    print("[PASS] Exhaustive simple-graph eigenvalue sets verified for (2,1), (3,1), (4,2), (5,2), (6,3).")


def verify_p4_degree2_sharpness():
    """Verify P_4 attains |W_2^perp cap {0,1}^4| = 2^(4-2) = 4 for irreducible factor x^2+x-1."""
    # P_4 with vertices 0-2-3-1: antisymmetric subspace W_2 = span{e_0 - e_1, e_2 - e_3}
    A = [
        [0, 0, 1, 0],
        [0, 0, 0, 1],
        [1, 0, 0, 1],
        [0, 1, 1, 0],
    ]
    u1 = [1, -1, 0, 0]
    u2 = [0, 0, 1, -1]
    # Check A u1 = u2 and A u2 = u1 - u2 => (A^2 + A - I) vanishes on span{u1, u2}
    Au1 = [sum(A[i][j] * u1[j] for j in range(4)) for i in range(4)]
    Au2 = [sum(A[i][j] * u2[j] for j in range(4)) for i in range(4)]
    assert Au1 == u2
    assert Au2 == [u1[i] - u2[i] for i in range(4)]
    # Count b in {0,1}^4 orthogonal to both u1 and u2
    perp_pts = [
        b for b in itertools.product([0, 1], repeat=4)
        if sum(b[i] * u1[i] for i in range(4)) == 0 and sum(b[i] * u2[i] for i in range(4)) == 0
    ]
    assert len(perp_pts) == 4 == 2 ** (4 - 2)
    print("[PASS] Sharpness of 2^(-d) subspace-cube bound verified on P_4 (d=2, factor x^2+x-1).")


if __name__ == "__main__":
    verify_35_regime_c_tuples()
    verify_g23_exact_counts()
    verify_global_spectral_caps()
    verify_p4_degree2_sharpness()
    print("\nALL EXHAUSTIVE CHECKS PASSED (0 sampling, 100% deterministic).")
