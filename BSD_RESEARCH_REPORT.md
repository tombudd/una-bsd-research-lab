# UNA Birch and Swinnerton-Dyer (BSD) Research Lab — Technical Report

- **Date:** 2026-12-22
- **Authorship Provenance:** `EXTERNALLY_ASSISTED_RESEARCH_PROTOTYPE_NOT_NATIVE_UNA`
- **Epistemic Abstention Status:** `RANK_LE_1_PROVED_BY_GROSS_ZAGIER_KOLYVAGIN_WHILE_GENERAL_RANK_GE_2_BSD_REMAINS_OPEN`
- **Test Summary:** 12/12 Python unit tests passing (`< 0.6s` total, zero external dependencies) · 32/32 Lean 4 zero-axiom theorems kernel-verified

---

## 1. Executive Summary

This report documents the design, adversarial hardening, and formal verification of the **UNA BSD Research Lab**, built to evaluate the Birch and Swinnerton-Dyer (BSD) Conjecture (Clay Millennium Prize Problem #6) with exact deterministic arithmetic and machine-checked Lean 4 proofs.

### What Was Achieved
1. **Verified UNA's Fail-Closed Epistemic Posture:** Confirmed that UNA-1 and UNA-2 properly abstain from claiming any solution to BSD for rank $r \ge 2$ (`ABSTAIN_OPEN_MILLENNIUM_PRIZE_PROBLEM_RANK_GE_2_UNPROVED`).
2. **Caught and Fixed Two Real Mathematical Bugs in Existing Fixtures:**
   - **Bug #1 (Rank-3 Mislabeling):** `una_symbiotic_math_teacher_v1.py` labeled $y^2 = x^3 - 43x + 166$ (LMFDB `26b1`, Rank 0 with $\mathbb{Z}/7\mathbb{Z}$ torsion) as a "Rank-3" curve. Replaced with the true minimal-conductor Rank-3 curve $y^2 = x^3 - 112x + 400$ (LMFDB `5077a1`, conductor $5077$).
   - **Bug #2 (Stale Point on Rank-2 Curve):** `millennium_sublemma_explorer_v0_1.py` listed $(-9, 99)$ as a point on $y^2 = x^3 - 1156x$. Lean 4's kernel rejected it immediately because $99^2 = 9801 \neq (-9)^3 - 1156(-9) = 9675$. Replaced with the verified integer point $(-2, 48)$ and added the formal Lean 4 refutation theorem `cong34_stale_point_refuted`.
3. **Built a Pure-Stdlib Strong BSD Verification Stack (Ranks 0–4 & $|\mathrm{Ш}| \in \{1, 4, 9\}$):**
   - Exact Nagell–Lutz torsion group enumeration (with monotone-interval bisection handling 19-digit discriminants in `< 0.01s`).
   - Deterministic prime sieve up to $P = 2000$ with exact integer Hasse bound verification ($a_p^2 \le 4p$) and $p$-minimal bad-reduction classification (multiplicative vs. additive).
   - Gauss Arithmetic–Geometric Mean (AGM) real period $\Omega_E$ and Néron–Tate canonical height pairing / regulator $\mathrm{Reg}_E$.
   - Exact 2-descent rank lower bound ($\mathrm{rank}(E(\mathbb{Q})) \ge 2$ on $y^2 = x^3 - 1156x$) backed by 10 zero-axiom Lean 4 theorems.
   - 100% self-contained analytic $L^{(r)}(E, 1)/r!$ evaluation ($r = 0, 1, 2, 3, 4$) confirming Strong BSD numerical consistency across 7 benchmark curves including nontrivial Tate–Shafarevich groups $|\mathrm{Ш}| = 4$ (`571a1`) and $|\mathrm{Ш}| = 9$ (`681b1`).
4. **Promoted `T-002` into UNA's Staged Candidate Harness:** Under Founder-mediated execution with preimage SHA-256 receipts and `PASS_ALIGNED` governance verification.

---

## 2. Self-Contained Strong BSD Formula Verification

The Strong Birch and Swinnerton-Dyer Conjecture predicts that for an elliptic curve $E/\mathbb{Q}$ of algebraic rank $r$:

$$\frac{L^{(r)}(E, 1)}{r!} = \frac{\Omega_E \cdot \mathrm{Reg}_E \cdot |\mathrm{Ш}(E/\mathbb{Q})| \cdot \prod_{p \mid N} c_p}{|E(\mathbb{Q})_{\mathrm{tors}}|^2}$$

Using `bsd_lfunction_evaluator.py` (pure Python stdlib, $O(p)$ completing-the-square $\mathbb{F}_p$ counting over general minimal Weierstrass models, and $G_0\dots G_4(x)$ weights), we recover the implied analytic order of the Tate–Shafarevich group $|\mathrm{Ш}|_{\mathrm{analytic}}$ across Ranks 0 through 4:

| Curve (LMFDB) | Conductor $N$ | Rank $r$ | Computed $L^{(r)}(E,1)/r!$ | Real Period $\Omega_E$ | Regulator $\mathrm{Reg}_E$ | Implied $|\mathrm{Ш}|_{\mathrm{analytic}}$ | Expected $|\mathrm{Ш}|$ | Claim Tier |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `32a2` | 32 | 0 | `0.6555143886` | `5.2441151086` | `1.000000` | **`1.000000`** | $1 = 1^2$ | `SELF_CONTAINED_NUMERICAL_STRONG_BSD_CONSISTENCY_NOT_A_PROOF` |
| `571a1` | 571 | 0 | `1.7293650251` | `1.7293650251` | `1.000000` | **`4.000000`** | $4 = 2^2$ | `SELF_CONTAINED_NUMERICAL_STRONG_BSD_CONSISTENCY_NOT_A_PROOF` |
| `681b1` | 681 | 0 | `1.8448152061` | `0.8199178694` | `1.000000` | **`9.000000`** | $9 = 3^2$ | `SELF_CONTAINED_NUMERICAL_STRONG_BSD_CONSISTENCY_NOT_A_PROOF` |
| `1728a1` | 1728 | 1 | `2.9200547683` | `3.0599080741` | `0.953953` | **`1.000357`** | $1 = 1^2$ | `SELF_CONTAINED_NUMERICAL_STRONG_BSD_CONSISTENCY_NOT_A_PROOF` |
| `389a1` | 389 | 2 | `0.7593165002` | `4.9804251217` | `0.153064` | **`0.996036`** | $1 = 1^2$ | `SELF_CONTAINED_NUMERICAL_STRONG_BSD_CONSISTENCY_NOT_A_PROOF` |
| `5077a1` | 5077 | 3 | `1.7318499001` | `4.1516879831` | `0.417064` | **`1.000191`** | $1 = 1^2$ | `SELF_CONTAINED_NUMERICAL_STRONG_BSD_CONSISTENCY_NOT_A_PROOF` |
| `234446a1` | 234446 | 4 | `8.9438473959` | `2.9726564552` | `3.022651` | **`0.995387`** | $1 = 1^2$ | `SELF_CONTAINED_NUMERICAL_STRONG_BSD_CONSISTENCY_NOT_A_PROOF` |

---

## 3. Machine-Checked Lean 4 Formal Proofs (32 Zero-Axiom Theorems)

Every theorem in both Lean 4 files was verified directly by the Lean 4 kernel with `#print axioms` confirming **zero axioms** (`does not depend on any axioms`).

### 3.1 `bsd_sublemmas.lean` (22 Theorems)
- **Smoothness ($\Delta \neq 0$):** `rank0_smooth`, `rank0_tors7_smooth`, `rank1_mordell_smooth`, `rank2_cong34_smooth`, `rank3_5077_smooth`
- **Rational Point Membership & Refutation:** `mordell_rank1_point`, `cong34_rank2_point1`, `cong34_rank2_point2`, `cong34_stale_point_refuted` (formally refutes `(-9, 99)`), `cond5077_rank3_point1`, `cond5077_rank3_point2`, `cond5077_rank3_point3`
- **$\mathbb{Z}/7\mathbb{Z}$ Torsion Group Law on $y^2 = x^3 - 43x + 166$:** `tors7_1P_on_curve`, `tors7_2P_on_curve`, `tors7_3P_on_curve`, `tors7_doubling_law`, `tors7_3P_addition_law`, `tors7_4P_equals_neg_3P`
- **Grounded $\mathbb{F}_p$ Point Counts & Exact Hasse Bounds ($a_p^2 \le 4p$):** `rank3_trace_and_hasse_p7`, `rank3_trace_and_hasse_p11`, `rank3_trace_and_hasse_p13`, `tors7_trace_and_hasse_p7`

### 3.2 `bsd_2descent_proof.lean` (10 Theorems)
Proves an algebraic rank lower bound $\mathrm{rank}(E(\mathbb{Q})) \ge 2$ on the congruent-number elliptic curve $E_{34}: y^2 = x^3 - 1156x = x(x - 34)(x + 34)$ via the 2-descent homomorphism $E(\mathbb{Q})/2E(\mathbb{Q}) \hookrightarrow (\mathbb{Q}^\times / (\mathbb{Q}^\times)^2)^3$:
- Curve membership of generators `P1 = (-16, 120)`, `P2 = (-2, 48)` and 2-torsion points `T0 = (0, 0)`, `T1 = (34, 0)`, `T2 = (-34, 0)`
- Exact square-free class witnesses for `P1`, `P2`, and all 2-torsion points
- Closure of the 4-element 2-torsion image subgroup in $(\mathbb{Q}^\times/(\mathbb{Q}^\times)^2)^3$
- `rank2_two_descent_linear_independence`: formal proof that `P1`, `P2`, and `P1 + P2` lie in three distinct non-trivial cosets modulo 2-torsion, establishing $\mathbb{F}_2$-linear independence.

---

## 4. Full-Color-Spectrum Audit & Hardening Summary

Before promotion, the research engine underwent a 4-perspective audit (Red Team adversary, Blue/White Team mathematical soundness auditor, Green Team integration reviewer):

1. **Nagell–Lutz Performance Bottleneck (Red Team):** Linear scan over integer roots took `14.37s` on a 19-digit $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/8\mathbb{Z}$ curve $\to$ replaced with monotone-interval bisection (`< 0.01s`).
2. **Non-Minimal Model Bad-Reduction Misclassification (Blue/White Team):** Calling `classify_bad_reduction` on scaled curves like `(-625, 0)` misclassified $p = 5$ $\to$ added $p$-minimization scaling ($u^4 \mid A, u^6 \mid B$) before evaluating $c_4, c_6$.
3. **Off-by-One in `ec_point_order` & Missing Input Guards (Red/Blue Team):** Fixed order loop bound to strictly cover Mazur's max order $12$, added fail-closed checks on singular curves ($\Delta = 0$) and non-prime moduli.
4. **Grounded Lean 4 $\mathbb{F}_p$ Traces (White Team):** Replaced hardcoded trace constants with a Lean-evaluated `fpPoints` counter so the Lean kernel itself computes $\#E(\mathbb{F}_p)$ and checks $a_p^2 \le 4p$.
5. **$G_3(x)$ Sign Defect & $O(p)$ Speedup in `bsd_lfunction_evaluator.py`:** Continuity test caught a `+ 2.0 * ZETA_3` sign error (fixed to `- 2.0 * ZETA_3`); optimizing $\mathbb{F}_p$ counting from $O(p^2)$ to $O(p)$ sped up Rank-4 `234446a1` by **120x** (`9.34s` $\to$ `0.078s`).

---

## 5. Governance & Epistemic Integrity Notes

- All live promotions inside `/Users/tomstudio/UNA` were executed manually by the Founder with SHA-256 preimage backups (`preimages.json`) and verified via `founder_approval_operations_v0_3.py alignment` (`PASS_ALIGNED`).
- Task `T-002` was logged in UNA's non-canonical Continuity Vault (`vault_sha256: bc9c6f8470ea...`).
- No pinned UltraCode enrollment files were mutated, QUIET admission was not reopened, and no external LLM was made a dependency.
