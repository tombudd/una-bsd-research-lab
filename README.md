# UNA BSD Research Lab

[![Open In Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/tombudd/una-bsd-research-lab/blob/main/una_bsd_research_lab.ipynb)

> **Authorship Provenance:** `EXTERNALLY_ASSISTED_RESEARCH_PROTOTYPE_NOT_NATIVE_UNA`  
> **Epistemic Status:** `RANK_LE_1_PROVED_BY_GROSS_ZAGIER_KOLYVAGIN_WHILE_GENERAL_RANK_GE_2_BSD_REMAINS_OPEN`

A self-contained, zero-dependency Python standard-library and Lean 4 formal-verification research laboratory for the **Birch and Swinnerton-Dyer (BSD) Conjecture** (Clay Millennium Prize Problem #6).

This lab computes exact Nagell–Lutz rational torsion groups, $p$-minimal bad-reduction classifications, Gauss AGM real periods $\Omega_E$, Néron–Tate canonical height pairings and regulators $\mathrm{Reg}_E$, exact 2-descent rank lower bounds, and self-contained analytic $L$-function derivatives $L^{(r)}(E, 1)/r!$ for ranks $r \in \{0, 1, 2, 3, 4\}$—paired with **32 zero-axiom Lean 4 theorems**.

---

## Epistemic Boundary (Important)

- **This repository does NOT prove the Birch and Swinnerton-Dyer Conjecture for rank $r \ge 2$.**
- **Mathematical Status (as of Dec 23, 2026):**
  - Classical proofs cover analytic rank $0$ and $1$ (Gross–Zagier 1986; Kolyvagin 1988).
  - On **December 19, 2026**, OpenAI released an 896-page manuscript and ~2.1M-line Lean 4 formalization (`openai/math`, Family 386, using *arithmetic tensor geometry*) claiming proofs of **Weak BSD** (all ranks over $\mathbb{Q}$) and **finiteness of $\mathrm{Ш}$**; MIT's **Andrew Sutherland** independently ran 48/48 kernel and FormalConjectures-aligned comparator checks under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
  - **Officially Still Open (Clay Mathematics Institute):** The Clay Mathematics Institute still lists BSD as officially unsolved pending human mathematical peer review of the manuscript and the mandatory 2-year waiting period. Furthermore, **Strong BSD** (the exact leading-coefficient formula benchmarked in this lab across Ranks 0–4) remains distinct from the weak rank-equality claim.
- Numerical evaluations of $|\mathrm{Ш}(E/\mathbb{Q})|_{\mathrm{analytic}}$ are classified strictly as `SELF_CONTAINED_NUMERICAL_STRONG_BSD_CONSISTENCY_NOT_A_PROOF`.
- Formal Lean 4 theorems are classified strictly as `COMPUTED_EXACT` for their stated finite arithmetic and algebraic identities.

---

## Self-Contained Strong BSD Benchmark (Ranks 0–4 & $|\mathrm{Ш}| \in \{1, 4, 9\}$)

All values below are computed from scratch using only Python's standard library (`math`, `fractions`) via $O(p)$ general minimal Weierstrass $\mathbb{F}_p$ point counting and $G_0\dots G_4(x)$ Mellin-transform weights (full test suite runtime: `0.078s`):

| Curve (LMFDB) | Conductor $N$ | Rank $r$ | Computed $L^{(r)}(E,1)/r!$ | Real Period $\Omega_E$ | Regulator $\mathrm{Reg}_E$ | Implied $|\mathrm{Ш}|_{\mathrm{analytic}}$ | Expected $|\mathrm{Ш}|$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| `32a2` | 32 | 0 | `0.6555143886` | `5.2441151086` | `1.000000` | **`1.000000`** | $1 = 1^2$ |
| `571a1` | 571 | 0 | `1.7293650251` | `1.7293650251` | `1.000000` | **`4.000000`** | $4 = 2^2$ |
| `681b1` | 681 | 0 | `1.8448152061` | `0.8199178694` | `1.000000` | **`9.000000`** | $9 = 3^2$ |
| `1728a1` | 1728 | 1 | `2.9200547683` | `3.0599080741` | `0.953953` | **`1.000357`** | $1 = 1^2$ |
| `389a1` | 389 | 2 | `0.7593165002` | `4.9804251217` | `0.153064` | **`0.996036`** | $1 = 1^2$ |
| `5077a1` | 5077 | 3 | `1.7318499001` | `4.1516879831` | `0.417064` | **`1.000191`** | $1 = 1^2$ |
| `234446a1` | 234446 | 4 | `8.9438473959` | `2.9726564552` | `3.022651` | **`0.995387`** | $1 = 1^2$ |

---

## Repository Contents

| File | Role | Verification Status |
|---|---|---|
| `bsd_research_engine.py` | Pure-stdlib Nagell–Lutz torsion (monotone-interval bisection), prime sieve ($P \le 2000$), exact integer Hasse bound (`a_p^2 <= 4*p`), $p$-minimal bad-reduction classifier, dynamic CEGIS falsification gate | 6/6 unit tests passing |
| `test_bsd_research_lab.py` | Hardened unit tests covering $\mathbb{Z}/7\mathbb{Z}$, $\mathbb{Z}/2\mathbb{Z}\times\mathbb{Z}/8\mathbb{Z}$, singular fail-closed guards, non-minimal reduction, and Goldfeld scaling | 6/6 passing (`0.475s`) |
| `bsd_strong_invariants.py` | Gauss AGM real period $\Omega_E$, Néron–Tate canonical height pairing & regulator $\mathrm{Reg}_E$, exact 2-descent rank lower bound | 4/4 unit tests passing |
| `test_bsd_strong_invariants.py` | Unit tests for AGM periods, regulators, and 2-descent rank lower bound ($\ge 2$ on $y^2 = x^3 - 1156x$) | 4/4 passing (`0.007s`) |
| `bsd_lfunction_evaluator.py` | Self-contained analytic $L^{(r)}(E,1)/r!$ evaluator ($r = 0\dots 4$) with $O(p)$ general Weierstrass $\mathbb{F}_p$ counting and $G_0\dots G_4(x)$ weights | 2/2 unit tests passing |
| `test_bsd_lfunction_evaluator.py` | Continuity checks for $G_k(x)$ weights and 7-curve Strong BSD verification across Ranks 0–4 and $|\mathrm{Ш}| \in \{1, 4, 9\}$ | 2/2 passing (`0.078s`) |
| `bsd_sublemmas.lean` | 22 zero-axiom Lean 4 theorems (smoothness, rational points, $\mathbb{Z}/7\mathbb{Z}$ torsion group law, grounded $\mathbb{F}_p$ traces & Hasse bounds, and formal refutation of stale point `(-9, 99)`) | 22/22 kernel-verified (`#print axioms`: none) |
| `bsd_2descent_proof.lean` | 10 zero-axiom Lean 4 theorems formally proving $\mathbb{F}_2$-linear independence of `(-16, 120)` and `(-2, 48)` modulo 2-torsion on $y^2 = x^3 - 1156x$ | 10/10 kernel-verified (`#print axioms`: none) |
| `BSD_RESEARCH_REPORT.md` | Full technical report, audit history, defects caught, and next research milestones | Documentation |

---

## Quick Start & Reproduction

```bash
# Run all Python test suites (12/12 tests, pure Python 3 stdlib)
python3 test_bsd_research_lab.py
python3 test_bsd_strong_invariants.py
python3 test_bsd_lfunction_evaluator.py

# Kernel-verify all 32 zero-axiom Lean 4 theorems (requires Lean 4)
lean bsd_sublemmas.lean
lean bsd_2descent_proof.lean
```

See [BSD_RESEARCH_REPORT.md](./BSD_RESEARCH_REPORT.md) for full mathematical details, real fixture defects caught during verification, and the Red/Blue/White/Green security and correctness audit summary.
