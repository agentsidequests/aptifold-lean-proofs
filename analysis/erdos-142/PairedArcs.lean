import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! A local kernel check of the paired-arc block's exclusion of upward wraps. -/

namespace PairedArcs

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def lowWidth (s t : R) : R :=
  min (1 / 2) (1 / 2 - s / 3 + s * t)

def highWidth (s v : R) : R :=
  min (s / 3 + 2 * s * v) (min (1 / 2) (2 * s / 3 - 2 * s * v))

def Low (s t u : R) : Prop :=
  0 < t ∧ t < 1 / 2 ∧ |u| < lowWidth s t / 2

def High (s t u center : R) : Prop :=
  1 / 2 < t ∧ t < 5 / 6 ∧ |u - center| < highWidth s (t - 1 / 2) / 4 ∧
    (center = -(1 / 4) ∨ center = 1 / 4)

def InBlock (s t u : R) : Prop :=
  Low s t u ∨ ∃ center, High s t u center

omit [IsStrictOrderedRing R] in
private lemma lowUpper (s t : R) : lowWidth s t ≤ 1 / 2 - s / 3 + s * t :=
  min_le_right _ _

omit [IsStrictOrderedRing R] in
private lemma highRising (s v : R) : highWidth s v ≤ s / 3 + 2 * s * v :=
  min_le_left _ _

omit [IsStrictOrderedRing R] in
private lemma highFalling (s v : R) : highWidth s v ≤ 2 * s / 3 - 2 * s * v :=
  le_trans (min_le_right _ _) (min_le_right _ _)

private lemma posT {s t u : R} (h : InBlock s t u) : 0 < t := by
  rcases h with ⟨h, _, _⟩ | ⟨_, h, _, _, _⟩ <;> linarith

private lemma cast_not_pos_unit {k : ℤ} (hl : (0 : R) < k) (hr : (k : R) < 1) :
    False := by
  have hil : (0 : ℤ) < k := by exact_mod_cast hl
  have hir : k < (1 : ℤ) := by exact_mod_cast hr
  omega

private lemma cast_not_neg_unit {k : ℤ} (hl : (-1 : R) < k) (hr : (k : R) < 0) :
    False := by
  have hil : (-1 : ℤ) < k := by exact_mod_cast hl
  have hir : k < (0 : ℤ) := by exact_mod_cast hr
  omega

private lemma twoLow {s tx ty tz ux uy uz cy : R} {j : ℤ}
    (hx : Low s tx ux) (hy : High s ty uy cy) (hz : Low s tz uz)
    (ht : tx + tz - 2 * ty = -1) (hu : ux + uz - 2 * uy = (j : R)) :
    False := by
  have hmul := congrArg (fun t : R => s * t) ht
  have hwidth : lowWidth s tx + lowWidth s tz + highWidth s (ty - 1 / 2) ≤ 1 := by
    nlinarith [lowUpper s tx, lowUpper s tz, highFalling s (ty - 1 / 2)]
  obtain ⟨hxl, hxr⟩ := abs_lt.mp hx.2.2
  obtain ⟨hyl, hyr⟩ := abs_lt.mp hy.2.2.1
  obtain ⟨hzl, hzr⟩ := abs_lt.mp hz.2.2
  have hol : -(1 / 2 : R) < ux + uz - 2 * (uy - cy) := by linarith
  have hor : ux + uz - 2 * (uy - cy) < 1 / 2 := by linarith
  rcases hy.2.2.2 with hcy | hcy
  · exact cast_not_pos_unit (R := R) (k := j) (by linarith) (by linarith)
  · exact cast_not_neg_unit (R := R) (k := j) (by linarith) (by linarith)

private lemma oneHigh {s tx ty tz ux uy uz cy cz : R} {j : ℤ}
    (hx : Low s tx ux) (hy : High s ty uy cy) (hz : High s tz uz cz)
    (ht : tx + tz - 2 * ty = -1) (hu : ux + uz - 2 * uy = (j : R)) :
    False := by
  have hmul := congrArg (fun t : R => s * t) ht
  have hwidth :
      lowWidth s tx + highWidth s (tz - 1 / 2) / 2 + highWidth s (ty - 1 / 2)
        ≤ 1 / 2 := by
    nlinarith [lowUpper s tx, highRising s (tz - 1 / 2), highFalling s (ty - 1 / 2)]
  obtain ⟨hxl, hxr⟩ := abs_lt.mp hx.2.2
  obtain ⟨hyl, hyr⟩ := abs_lt.mp hy.2.2.1
  obtain ⟨hzl, hzr⟩ := abs_lt.mp hz.2.2.1
  have hol : -(1 / 4 : R) < ux + (uz - cz) - 2 * (uy - cy) := by linarith
  have hor : ux + (uz - cz) - 2 * (uy - cy) < 1 / 4 := by linarith
  rcases hy.2.2.2 with hcy | hcy <;> rcases hz.2.2.2 with hcz | hcz
  · exact cast_not_pos_unit (R := R) (k := j) (by linarith) (by linarith)
  · exact cast_not_pos_unit (R := R) (k := j) (by linarith) (by linarith)
  · exact cast_not_neg_unit (R := R) (k := j) (by linarith) (by linarith)
  · exact cast_not_neg_unit (R := R) (k := j) (by linarith) (by linarith)

/-- The first coordinate cannot wrap upward when the second coordinate
    satisfies the modular midpoint equation. This covers the uncut block. -/
theorem noUpwardWrap {s tx ty tz ux uy uz : R} {j : ℤ}
    (hx : InBlock s tx ux) (hy : InBlock s ty uy) (hz : InBlock s tz uz)
    (ht : tx + tz - 2 * ty = -1) (hu : ux + uz - 2 * uy = (j : R)) : False := by
  have htx := posT hx
  have htz := posT hz
  have hty : 1 / 2 < ty := by linarith
  rcases hy with hy | ⟨cy, hy⟩
  · linarith [hy.2.1]
  rcases hx with hx | ⟨cx, hx⟩ <;> rcases hz with hz | ⟨cz, hz⟩
  · exact twoLow hx hy hz ht hu
  · exact oneHigh hx hy hz ht hu
  · exact oneHigh hz hy hx (by linarith) (by linarith)
  · linarith [hx.1, hz.1, hy.2.1]

#print axioms noUpwardWrap

end PairedArcs
