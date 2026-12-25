"""
UNA BSD Research Lab — Exact Tate's Algorithm (Tamagawa c_p & Conductor N) (V0.1)
=================================================================================
Authorship Provenance: EXTERNALLY_ASSISTED_RESEARCH_PROTOTYPE_NOT_NATIVE_UNA
Epistemic Status:      COMPUTED_EXACT_LOCAL_REDUCTION_INVARIANTS

100% Pure Python 3 Standard Library (math):
Computes exact local reduction invariants for any smooth integral general
Weierstrass elliptic curve:
    y^2 + a1*x*y + a3*y = x^3 + a2*x^2 + a4*x + a6
at every prime p dividing the discriminant Delta:
  - Kodaira fiber type (I_0, I_n, II, III, IV, I_0^*, I_n^*, IV^*, III^*, II^*)
  - Exact conductor exponent f_p (N = prod_{p|Delta} p^{f_p})
  - Exact Tamagawa number c_p = [E(Q_p) : E^0(Q_p)]
Implements Silverman's Advanced Topics in the Arithmetic of Elliptic Curves,
Ch. IV §9 (Tate's Algorithm) with zero external libraries and zero lookup tables!
"""

from __future__ import annotations

import math
from typing import Dict, List, Tuple

AUTHORSHIP_PROVENANCE = "EXTERNALLY_ASSISTED_RESEARCH_PROTOTYPE_NOT_NATIVE_UNA"


def _vp(n: int, p: int) -> int:
    """p-adic valuation v_p(n) for integer n (returns 10**9 for n == 0)."""
    if n == 0:
        return 10**9
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def _weierstrass_invariants(a1: int, a2: int, a3: int, a4: int, a6: int) -> Tuple[int, int, int, int, int, int, int]:
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 * b2 * b2 + 36 * b2 * b4 - 216 * b6
    disc = -b2 * b2 * b8 - 8 * b4 * b4 * b4 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    return b2, b4, b6, b8, c4, c6, disc


def _shift_weierstrass(a1: int, a2: int, a3: int, a4: int, a6: int, r: int, s: int, t: int) -> Tuple[int, int, int, int, int]:
    """Apply integer change of variables x = x' + r, y = y' + s*x' + t."""
    na1 = a1 + 2 * s
    na2 = a2 - s * a1 + 3 * r - s * s
    na3 = a3 + r * a1 + 2 * t
    na4 = a4 - s * a3 + 2 * r * a2 - (t + r * s) * a1 + 3 * r * r - 2 * s * t
    na6 = a6 + r * a4 + r * r * a2 + r * r * r - t * a3 - t * t - r * t * a1
    return na1, na2, na3, na4, na6


def _roots_mod_p_quadratic(A: int, B: int, C: int, p: int) -> int:
    """Count distinct roots of A*T^2 + B*T + C = 0 (mod p) for A != 0 mod p."""
    A %= p
    B %= p
    C %= p
    if A == 0:
        return 1 if B != 0 else (p if C == 0 else 0)
    if p == 2:
        cnt = 0
        for x in (0, 1):
            if (A * x * x + B * x + C) % 2 == 0:
                cnt += 1
        return cnt
    disc = (B * B - 4 * A * C) % p
    if disc == 0:
        return 1
    return 2 if pow(disc, (p - 1) // 2, p) == 1 else 0


def _roots_mod_p_cubic(a: int, b: int, c: int, d: int, p: int) -> List[int]:
    """Return distinct roots (with multiplicity via derivative check) of a*T^3+b*T^2+c*T+d = 0 mod p."""
    roots = []
    for x in range(p):
        if (a * x * x * x + b * x * x + c * x + d) % p == 0:
            roots.append(x)
    return roots


def _cubic_root_pattern_mod_p(a: int, b: int, c: int, d: int, p: int) -> Tuple[int, int]:
    """
    For cubic P(T) = a*T^3 + b*T^2 + c*T + d (mod p) with a != 0 mod p, return
    (num_distinct_roots_in_Fp, max_multiplicity_over_Fp_bar).
    """
    # Derivative P'(T) = 3a T^2 + 2b T + c; check roots in F_p and discriminant
    roots = _roots_mod_p_cubic(a, b, c, d, p)
    # Check multiplicity of each root in F_p
    max_mult = 1
    for r in roots:
        deriv1 = (3 * a * r * r + 2 * b * r + c) % p
        if deriv1 == 0:
            deriv2 = (6 * a * r + 2 * b) % p
            if p == 2:
                # For p=2, (T - r)^3 = T^3 + r*T^2 + r^2*T + r^3
                if (a - 1) % 2 == 0 and (b - r) % 2 == 0 and (c - r * r) % 2 == 0 and (d - r * r * r) % 2 == 0:
                    max_mult = max(max_mult, 3)
                else:
                    max_mult = max(max_mult, 2)
            elif p == 3:
                # (T - r)^3 = T^3 - r^3 mod 3
                if b % 3 == 0 and c % 3 == 0:
                    max_mult = max(max_mult, 3)
                else:
                    max_mult = max(max_mult, 2)
            else:
                max_mult = max(max_mult, 3 if deriv2 == 0 else 2)
    # If no root in F_p had mult >= 2, check if cubic has repeated root over F_p_bar via discriminant
    if max_mult == 1:
        disc = (18 * a * b * c * d - 4 * b * b * b * d + b * b * c * c - 4 * a * c * c * c - 27 * a * a * d * d) % p
        if disc == 0:
            max_mult = 2
    return len(roots), max_mult


def _find_singular_point_mod_p(a1: int, a2: int, a3: int, a4: int, a6: int, p: int) -> Tuple[int, int]:
    """Find the unique singular point (x0, y0) mod p of E mod p in O(p) time."""
    if p == 2:
        for x in (0, 1):
            for y in (0, 1):
                f = (y * y + a1 * x * y + a3 * y - x * x * x - a2 * x * x - a4 * x - a6) % 2
                fx = (a1 * y - 3 * x * x - 2 * a2 * x - a4) % 2
                fy = (2 * y + a1 * x + a3) % 2
                if f == 0 and fx == 0 and fy == 0:
                    return x, y
        raise RuntimeError("Singular point not found mod p=2")
    inv2 = (p + 1) // 2
    for x in range(p):
        y = (-(a1 * x + a3) * inv2) % p
        fx = (a1 * y - 3 * x * x - 2 * a2 * x - a4) % p
        if fx != 0:
            continue
        f = (y * y + a1 * x * y + a3 * y - x * x * x - a2 * x * x - a4 * x - a6) % p
        if f == 0:
            return x, y
    raise RuntimeError(f"Singular point not found mod p={p}")


def tates_algorithm_at_prime(a1: int, a2: int, a3: int, a4: int, a6: int, p: int) -> Dict[str, object]:
    """
    Run Tate's Algorithm at a single prime p on an integral Weierstrass model.
    Returns kodaira_type, conductor_exponent f_p, tamagawa_number c_p, and minimal_valuation v_p(Delta_min).
    """
    if p < 2:
        raise ValueError("p must be prime >= 2")

    while True:
        b2, b4, b6, b8, c4, c6, disc = _weierstrass_invariants(a1, a2, a3, a4, a6)
        if disc == 0:
            raise ValueError("Singular curve (Delta = 0)")
        v_disc = _vp(disc, p)

        # Step 1: Good reduction
        if v_disc == 0:
            return {"p": p, "kodaira": "I_0", "f_p": 0, "c_p": 1, "v_disc_min": 0}

        # Step 2: Move singular point to (0, 0) mod p
        x0, y0 = _find_singular_point_mod_p(a1, a2, a3, a4, a6, p)
        a1, a2, a3, a4, a6 = _shift_weierstrass(a1, a2, a3, a4, a6, x0, 0, y0)
        b2, b4, b6, b8, c4, c6, disc = _weierstrass_invariants(a1, a2, a3, a4, a6)

        # Multiplicative reduction (I_n): p does not divide b2 (equivalently p does not divide c4)
        if b2 % p != 0:
            # Tangent cone T^2 + a1*T - a2 = 0 mod p
            n_roots = _roots_mod_p_quadratic(1, a1, -a2, p)
            if n_roots == 2:
                # Split multiplicative
                cp = v_disc
                ap_bad = 1
            else:
                # Non-split multiplicative
                cp = 2 if (v_disc % 2 == 0) else 1
                ap_bad = -1
            return {"p": p, "kodaira": f"I_{v_disc}", "f_p": 1, "c_p": cp, "a_p": ap_bad, "v_disc_min": v_disc}

        # Step 3: Additive reduction; check Type II (p^2 does not divide a6)
        if a6 % (p * p) != 0:
            return {"p": p, "kodaira": "II", "f_p": v_disc, "c_p": 1, "v_disc_min": v_disc}

        # Step 4: Type III (p^3 does not divide b8)
        if b8 % (p ** 3) != 0:
            return {"p": p, "kodaira": "III", "f_p": v_disc - 1, "c_p": 2, "v_disc_min": v_disc}

        # Step 5: Type IV (p^3 does not divide b6)
        if b6 % (p ** 3) != 0:
            # T^2 + (a3/p)*T - (a6/p^2) = 0 mod p
            n_roots = _roots_mod_p_quadratic(1, a3 // p, -(a6 // (p * p)), p)
            cp = 3 if n_roots == 2 else 1
            return {"p": p, "kodaira": "IV", "f_p": v_disc - 2, "c_p": cp, "v_disc_min": v_disc}

        # Step 6: Adjust so p|a1, p|a2, p^2|a3, p^2|a4, p^3|a6
        # Find s mod p with s^2 + a1*s - a2 = 0 mod p (exists since p|b2 => double root)
        s_shift = 0
        for s in range(p):
            if (s * s + a1 * s - a2) % p == 0:
                s_shift = s
                break
        if s_shift != 0:
            a1, a2, a3, a4, a6 = _shift_weierstrass(a1, a2, a3, a4, a6, 0, s_shift, 0)
        # Find t1 mod p with (a3/p + 2*t1) ... specifically t = t1*p so p^2 | a3 and p^3 | a6
        t_shift = 0
        for t1 in range(p):
            t = t1 * p
            na3 = a3 + 2 * t
            na6 = a6 - t * a3 - t * t
            if na3 % (p * p) == 0 and na6 % (p ** 3) == 0:
                t_shift = t
                break
        if t_shift != 0:
            a1, a2, a3, a4, a6 = _shift_weierstrass(a1, a2, a3, a4, a6, 0, 0, t_shift)

        # Cubic P(T) = T^3 + (a2/p)*T^2 + (a4/p^2)*T + (a6/p^3) mod p
        a2_1 = a2 // p
        a4_2 = a4 // (p * p)
        a6_3 = a6 // (p ** 3)
        n_roots, max_mult = _cubic_root_pattern_mod_p(1, a2_1, a4_2, a6_3, p)

        if max_mult == 1:
            # Type I_0^*: 3 distinct roots over F_p_bar
            cp = 1 + n_roots
            return {"p": p, "kodaira": "I_0^*", "f_p": v_disc - 4, "c_p": cp, "v_disc_min": v_disc}

        if max_mult == 2:
            # Step 7: Type I_n^* (double root in F_p, simple root in F_p)
            # Shift double root to 0 via x -> x + r1*p
            double_r = 0
            for r in range(p):
                val = (r * r * r + a2_1 * r * r + a4_2 * r + a6_3) % p
                deriv = (3 * r * r + 2 * a2_1 * r + a4_2) % p
                if val == 0 and deriv == 0:
                    double_r = r
                    break
            if double_r != 0:
                a1, a2, a3, a4, a6 = _shift_weierstrass(a1, a2, a3, a4, a6, double_r * p, 0, 0)
            # Loop to determine n >= 1 for I_n^*
            k = 1
            while True:
                # Odd k: quadratic in Y: Y^2 + (a3/p^{(k+3)//2})*Y - (a6/p^{k+3}) = 0 mod p
                if k % 2 == 1:
                    m = (k + 3) // 2
                    a3_m = a3 // (p ** m)
                    a6_2m = a6 // (p ** (2 * m))
                    nr = _roots_mod_p_quadratic(1, a3_m, -a6_2m, p)
                    if nr != 1:
                        cp = 4 if nr == 2 else 2
                        return {"p": p, "kodaira": f"I_{k}^*", "f_p": v_disc - 4 - k, "c_p": cp, "v_disc_min": v_disc}
                    # Double root -> shift y by t1 * p^m
                    for t1 in range(p):
                        if (t1 * t1 + a3_m * t1 - a6_2m) % p == 0:
                            a1, a2, a3, a4, a6 = _shift_weierstrass(a1, a2, a3, a4, a6, 0, 0, t1 * (p ** m))
                            break
                else:
                    # Even k: quadratic in X: (a2/p)*X^2 + (a4/p^{k//2+2})*X + (a6/p^{k+3}) = 0 mod p
                    m = k // 2 + 1
                    a2_1 = a2 // p
                    a4_m1 = a4 // (p ** (m + 1))
                    a6_2m1 = a6 // (p ** (2 * m + 1))
                    nr = _roots_mod_p_quadratic(a2_1, a4_m1, a6_2m1, p)
                    if nr != 1:
                        cp = 4 if nr == 2 else 2
                        return {"p": p, "kodaira": f"I_{k}^*", "f_p": v_disc - 4 - k, "c_p": cp, "v_disc_min": v_disc}
                    for r1 in range(p):
                        if (a2_1 * r1 * r1 + a4_m1 * r1 + a6_2m1) % p == 0:
                            a1, a2, a3, a4, a6 = _shift_weierstrass(a1, a2, a3, a4, a6, r1 * (p ** m), 0, 0)
                            break
                k += 1

        # Triple root (max_mult == 3): shift triple root to 0 via x -> x + r1*p
        triple_r = _roots_mod_p_cubic(1, a2_1, a4_2, a6_3, p)[0]
        if triple_r != 0:
            a1, a2, a3, a4, a6 = _shift_weierstrass(a1, a2, a3, a4, a6, triple_r * p, 0, 0)

        # Step 8: Type IV^* — quadratic Y^2 + (a3/p^2)*Y - (a6/p^4) = 0 mod p
        a3_2 = a3 // (p * p)
        a6_4 = a6 // (p ** 4)
        nr = _roots_mod_p_quadratic(1, a3_2, -a6_4, p)
        if nr != 1:
            cp = 3 if nr == 2 else 1
            return {"p": p, "kodaira": "IV^*", "f_p": v_disc - 6, "c_p": cp, "v_disc_min": v_disc}
        # Double root -> shift y by t1 * p^2
        for t1 in range(p):
            if (t1 * t1 + a3_2 * t1 - a6_4) % p == 0:
                a1, a2, a3, a4, a6 = _shift_weierstrass(a1, a2, a3, a4, a6, 0, 0, t1 * p * p)
                break

        # Step 9: Type III^* (p^4 does not divide a4)
        if a4 % (p ** 4) != 0:
            return {"p": p, "kodaira": "III^*", "f_p": v_disc - 7, "c_p": 2, "v_disc_min": v_disc}

        # Step 10: Type II^* (p^6 does not divide a6)
        if a6 % (p ** 6) != 0:
            return {"p": p, "kodaira": "II^*", "f_p": v_disc - 8, "c_p": 1, "v_disc_min": v_disc}

        # Step 11: Non-minimal model! Rescale (a_i /= p^i) and repeat
        a1 //= p
        a2 //= p * p
        a3 //= p ** 3
        a4 //= p ** 4
        a6 //= p ** 6


def factor_prime_divisors(n: int) -> List[int]:
    """Return sorted distinct prime divisors of |n|."""
    n = abs(n)
    if n <= 1:
        return []
    primes: List[int] = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            primes.append(d)
            while n % d == 0:
                n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        primes.append(n)
    return primes


def compute_conductor_and_tamagawa(a1: int, a2: int, a3: int, a4: int, a6: int) -> Dict[str, object]:
    """
    Automatically compute the exact conductor N and total Tamagawa product prod(c_p)
    from any smooth integral Weierstrass curve [a1, a2, a3, a4, a6] with ZERO lookup tables.
    """
    _, _, _, _, _, _, disc = _weierstrass_invariants(a1, a2, a3, a4, a6)
    if disc == 0:
        raise ValueError("Singular curve (Delta = 0)")
    bad_primes = factor_prime_divisors(disc)
    conductor = 1
    tamagawa_prod = 1
    local_data = []
    for p in bad_primes:
        info = tates_algorithm_at_prime(a1, a2, a3, a4, a6, p)
        if info["f_p"] > 0:
            conductor *= p ** int(info["f_p"])
            tamagawa_prod *= int(info["c_p"])
            local_data.append(info)
    return {
        "a_invariants": [a1, a2, a3, a4, a6],
        "conductor_N": conductor,
        "tamagawa_product": tamagawa_prod,
        "local_reduction": local_data,
        "claim_tier": "COMPUTED_EXACT_TATES_ALGORITHM",
    }
