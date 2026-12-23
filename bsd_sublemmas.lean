/-
  UNA BSD Research Lab — Pure Lean 4 Formal Sublemma Harness (V0.2 Hardened)
  ==========================================================================
  Authorship Provenance: EXTERNALLY_ASSISTED_RESEARCH_PROTOTYPE_NOT_NATIVE_UNA
  Zero external dependencies (pure Lean 4 Init); zero `sorryAx`.

  Verifies:
  1. Non-singular discriminants (Delta != 0) for Rank 0, 1, 2, 3 reference curves.
  2. Exact integer rational points on Rank 1 (Mordell), Rank 2 (congruent 34),
     and Rank 3 (conductor 5077: y^2 = x^3 - 112x + 400), plus formal refutation
     of the stale (-9, 99) point from UNA's original fixture.
  3. Exact 7-torsion orbit of P = (3, 8) on y^2 = x^3 - 43x + 166
     (confirming 2P=(-5,-16), 3P=(11,-32), 4P=(11,32) = -3P, hence 7P = O).
  4. Grounded F_p point-counting & Hasse bound |a_p|^2 <= 4*p certificates on
     the Rank-3 curve y^2 = x^3 - 112x + 400 at p = 7, 11, 13 computed directly
     inside the Lean 4 kernel (no hardcoded a_p values).
  5. Complete `#print axioms` audit across ALL 22 theorems.
-/

namespace UnaBsdSublemmas

-- Short Weierstrass discriminant Delta = -16 * (4 * A^3 + 27 * B^2)
def weierstrassDisc (A B : Int) : Int :=
  -16 * (4 * A * A * A + 27 * B * B)

-- Curve membership predicate y^2 = x^3 + A*x + B
abbrev onCurve (A B x y : Int) : Prop :=
  y * y = x * x * x + A * x + B

-- Exact F_p projective point counter inside Lean 4: #E(F_p) = 1 + #{(x,y) in [0..p-1]^2 : y^2 == x^3 + A*x + B (mod p)}
def countY (A B : Int) (p : Nat) (x : Int) : Nat → Nat
  | 0 => 0
  | y' + 1 =>
    let y : Int := Int.ofNat y'
    let lhs := (y * y) % Int.ofNat p
    let rhs := ((x * x * x + A * x + B) % Int.ofNat p + Int.ofNat p) % Int.ofNat p
    let hit := if lhs == rhs then 1 else 0
    hit + countY A B p x y'

def countXY (A B : Int) (p : Nat) : Nat → Nat
  | 0 => 0
  | x' + 1 => countY A B p (Int.ofNat x') p + countXY A B p x'

def fpPoints (A B : Int) (p : Nat) : Int :=
  1 + Int.ofNat (countXY A B p p)

def frobeniusTrace (A B : Int) (p : Nat) : Int :=
  Int.ofNat p + 1 - fpPoints A B p

-- 1. Smoothness (Delta != 0) across Rank 0, 1, 2, 3 reference curves
theorem rank0_smooth : weierstrassDisc (-1) 0 ≠ 0 := by decide
theorem rank0_tors7_smooth : weierstrassDisc (-43) 166 ≠ 0 := by decide
theorem rank1_mordell_smooth : weierstrassDisc 0 (-2) ≠ 0 := by decide
theorem rank2_cong34_smooth : weierstrassDisc (-1156) 0 ≠ 0 := by decide
theorem rank3_5077_smooth : weierstrassDisc (-112) 400 ≠ 0 := by decide

-- 2. Exact rational points on Rank 1, 2, 3 curves + refutation of stale (-9, 99)
theorem mordell_rank1_point : onCurve 0 (-2) 3 5 := rfl
theorem cong34_rank2_point1 : onCurve (-1156) 0 (-16) 120 := rfl
theorem cong34_rank2_point2 : onCurve (-1156) 0 (-2) 48 := rfl
theorem cong34_stale_point_refuted : ¬ onCurve (-1156) 0 (-9) 99 := by decide
theorem cond5077_rank3_point1 : onCurve (-112) 400 0 20 := rfl
theorem cond5077_rank3_point2 : onCurve (-112) 400 4 4 := rfl
theorem cond5077_rank3_point3 : onCurve (-112) 400 (-8) 28 := rfl

-- 3. Exact 7-torsion verification on y^2 = x^3 - 43x + 166 for P = (3, 8)
theorem tors7_1P_on_curve : onCurve (-43) 166 3 8 := rfl
theorem tors7_2P_on_curve : onCurve (-43) 166 (-5) (-16) := rfl
theorem tors7_3P_on_curve : onCurve (-43) 166 11 (-32) := rfl

theorem tors7_doubling_law :
    (3 * 3 * 3 - 43 = (-1) * (2 * 8)) ∧
    ((-1) * (-1) - 3 - 3 = -5) ∧
    ((-1) * (3 - (-5)) - 8 = -16) := by decide

theorem tors7_3P_addition_law :
    ((-16 - 8) = 3 * (-5 - 3)) ∧
    (3 * 3 - 3 - (-5) = 11) ∧
    (3 * (3 - 11) - 8 = -32) := by decide

theorem tors7_4P_equals_neg_3P :
    (3 * (-5) * (-5) - 43 = (-1) * (2 * (-16))) ∧
    ((-1) * (-1) - (-5) - (-5) = 11) ∧
    ((-1) * ((-5) - 11) - (-16) = 32) ∧
    (32 + (-32) = 0) := by decide

-- 4. Grounded F_p Frobenius trace & Hasse bound certificates on Rank-3 curve y^2 = x^3 - 112x + 400
theorem rank3_trace_and_hasse_p7 :
    frobeniusTrace (-112) 400 7 = -4 ∧
    (frobeniusTrace (-112) 400 7) * (frobeniusTrace (-112) 400 7) <= 4 * 7 := by decide

theorem rank3_trace_and_hasse_p11 :
    frobeniusTrace (-112) 400 11 = -6 ∧
    (frobeniusTrace (-112) 400 11) * (frobeniusTrace (-112) 400 11) <= 4 * 11 := by decide

theorem rank3_trace_and_hasse_p13 :
    frobeniusTrace (-112) 400 13 = -4 ∧
    (frobeniusTrace (-112) 400 13) * (frobeniusTrace (-112) 400 13) <= 4 * 13 := by decide

theorem tors7_trace_and_hasse_p7 :
    frobeniusTrace (-43) 166 7 = 1 ∧
    (frobeniusTrace (-43) 166 7) * (frobeniusTrace (-43) 166 7) <= 4 * 7 := by decide

-- 5. Complete Kernel Axiom Audit (ALL 22 theorems — must report zero axioms)
#print axioms rank0_smooth
#print axioms rank0_tors7_smooth
#print axioms rank1_mordell_smooth
#print axioms rank2_cong34_smooth
#print axioms rank3_5077_smooth
#print axioms mordell_rank1_point
#print axioms cong34_rank2_point1
#print axioms cong34_rank2_point2
#print axioms cong34_stale_point_refuted
#print axioms cond5077_rank3_point1
#print axioms cond5077_rank3_point2
#print axioms cond5077_rank3_point3
#print axioms tors7_1P_on_curve
#print axioms tors7_2P_on_curve
#print axioms tors7_3P_on_curve
#print axioms tors7_doubling_law
#print axioms tors7_3P_addition_law
#print axioms tors7_4P_equals_neg_3P
#print axioms rank3_trace_and_hasse_p7
#print axioms rank3_trace_and_hasse_p11
#print axioms rank3_trace_and_hasse_p13
#print axioms tors7_trace_and_hasse_p7

end UnaBsdSublemmas
