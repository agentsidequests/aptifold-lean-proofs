import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Modular midpoint and energy inequalities for the paired-arc torus block. -/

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


namespace PairedArcs

section Energy

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def InCut (s gap t u : R) : Prop :=
  (Low s t u ∧ t < 1 / 2 - gap) ∨ ∃ c, High s t u c

def phase (t u : R) : R :=
  if t < 1 / 2 then 0 else if u < 0 then -(1 / 4) else 1 / 4

def energy (gap t u : R) : R :=
  (6 / gap ^ 2) * t ^ 2 + 8 * (u - phase t u) ^ 2

omit [IsStrictOrderedRing R] in
private lemma lowCap (s t : R) : lowWidth s t ≤ 1 / 2 := min_le_left _ _

omit [IsStrictOrderedRing R] in
private lemma highCap (s v : R) : highWidth s v ≤ 1 / 2 :=
  le_trans (min_le_right _ _) (min_le_left _ _)

omit [IsStrictOrderedRing R] in
private lemma inCut_inBlock {s gap t u : R} (h : InCut s gap t u) : InBlock s t u :=
  h.elim (fun l => Or.inl l.1) Or.inr

theorem inCut_bounds {s gap t u : R} (h : InCut s gap t u) :
    0 < t ∧ t < 1 ∧ -(1 / 2) < u ∧ u < 1 / 2 ∧ |u - phase t u| < 1 / 4 := by
  rcases h with ⟨⟨ht, hb, hu⟩, _⟩ | ⟨c, ht, hb, hu, hc⟩
  · have hcu := lowCap s t
    obtain ⟨hl, hr⟩ := abs_lt.mp hu
    have hp : phase t u = 0 := ite_eq_left hb
    refine ⟨ht, by linarith, by linarith, by linarith, ?_⟩
    rw [hp, sub_zero]
    linarith
  · have hcu := highCap s (t - 1 / 2)
    obtain ⟨hl, hr⟩ := abs_lt.mp hu
    have hnt : ¬ t < 1 / 2 := not_lt_of_ge ht.le
    have hp : phase t u = c := by
      unfold phase
      rw [ite_eq_right hnt]
      rcases hc with hc | hc
      · rw [ite_eq_left (by linarith), hc]
      · rw [ite_eq_right (not_lt_of_ge (by linarith)), hc]
    refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
    · rcases hc with hc | hc <;> linarith
    · rcases hc with hc | hc <;> linarith
    · rw [hp]
      linarith

omit [IsStrictOrderedRing R] in
private lemma cut_low {s gap t u : R} (h : InCut s gap t u) (ht : t < 1 / 2) :
    Low s t u ∧ t < 1 / 2 - gap := by
  rcases h with l | ⟨_, h⟩
  · exact l
  · exact (not_lt_of_gt h.1 ht).elim

private lemma cut_high {s gap t u : R} (h : InCut s gap t u) (ht : ¬ t < 1 / 2) :
    1 / 2 < t ∧ (phase t u = -(1 / 4) ∨ phase t u = 1 / 4) ∧
      |u - phase t u| < 1 / 8 := by
  rcases h with ⟨l, _⟩ | ⟨c, hb, _, hu, hc⟩
  · exact (ht l.2.1).elim
  · have hcap := highCap s (t - 1 / 2)
    obtain ⟨hl, hr⟩ := abs_lt.mp hu
    have hp : phase t u = c := by
      unfold phase
      rw [ite_eq_right ht]
      rcases hc with hc | hc
      · rw [ite_eq_left (by linarith), hc]
      · rw [ite_eq_right (not_lt_of_ge (by linarith)), hc]
    exact ⟨hb, hp ▸ hc, by rw [hp]; linarith⟩

private lemma int_eq_zero_of_unit {j : ℤ} (hl : (-1 : R) < (j : R)) (hr : (j : R) < 1) :
    j = 0 := by
  have hl' : (-1 : ℤ) < j := by exact_mod_cast hl
  have hr' : j < 1 := by exact_mod_cast hr
  omega

private lemma centered_midpoint_high {px py pz wx wy wz : R} {j : ℤ}
    (hx : px = -(1 / 4) ∨ px = 1 / 4) (hy : py = -(1 / 4) ∨ py = 1 / 4)
    (hz : pz = -(1 / 4) ∨ pz = 1 / 4)
    (hwx : |wx| < 1 / 8) (hwy : |wy| < 1 / 8) (hwz : |wz| < 1 / 8)
    (heq : (px + wx) + (pz + wz) - 2 * (py + wy) = (j : R)) :
    px = pz ∧ wx + wz = 2 * wy := by
  obtain ⟨hxl, hxr⟩ := abs_lt.mp hwx
  obtain ⟨hyl, hyr⟩ := abs_lt.mp hwy
  obtain ⟨hzl, hzr⟩ := abs_lt.mp hwz
  have hl : -(1 / 2 : R) < wx + wz - 2 * wy := by linarith
  have hr : wx + wz - 2 * wy < (1 / 2 : R) := by linarith
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;>
    rw [hx, hy, hz] at heq
  · have hj := int_eq_zero_of_unit (R := R) (j := j) (by linarith) (by linarith)
    simp only [hj, Int.cast_zero] at heq
    exact ⟨hx.trans hz.symm, by linarith⟩
  · exact (cast_not_pos_unit (R := R) (k := j) (by linarith) (by linarith)).elim
  · have hj := int_eq_zero_of_unit (R := R) (j := j + 1) (by push_cast; linarith)
        (by push_cast; linarith)
    have hj' : (j : R) = -1 := by exact_mod_cast (show j = -1 by omega)
    exact ⟨hx.trans hz.symm, by linarith⟩
  · exact (cast_not_neg_unit (R := R) (k := j) (by linarith) (by linarith)).elim
  · exact (cast_not_pos_unit (R := R) (k := j) (by linarith) (by linarith)).elim
  · have hj := int_eq_zero_of_unit (R := R) (j := j - 1) (by push_cast; linarith)
        (by push_cast; linarith)
    have hj' : (j : R) = 1 := by exact_mod_cast (show j = 1 by omega)
    exact ⟨hx.trans hz.symm, by linarith⟩
  · exact (cast_not_neg_unit (R := R) (k := j) (by linarith) (by linarith)).elim
  · have hj := int_eq_zero_of_unit (R := R) (j := j) (by linarith) (by linarith)
    simp only [hj, Int.cast_zero] at heq
    exact ⟨hx.trans hz.symm, by linarith⟩

private lemma sq_sub_bound {x z : R} (hx : -(1 / 2) < x) (hx' : x < 1 / 2)
    (hz : -(1 / 2) < z) (hz' : z < 1 / 2) : (x - z) ^ 2 ≤ 1 := by
  have hl : 0 ≤ 1 + (x - z) := by linarith
  have hr : 0 ≤ 1 - (x - z) := by linarith
  nlinarith [mul_nonneg hl hr]

private lemma sq_sub_bound' {x z : R} (hx : 0 < x) (hx' : x < 1)
    (hz : 0 < z) (hz' : z < 1) : (x - z) ^ 2 ≤ 1 := by
  have hl : 0 ≤ 1 + (x - z) := by linarith
  have hr : 0 ≤ 1 - (x - z) := by linarith
  nlinarith [mul_nonneg hl hr]

theorem energy_nonneg (gap t u : R) : 0 ≤ energy gap t u := by
  unfold energy
  positivity

theorem energy_le {s gap t u : R} (hg : 0 < gap) (hg' : gap < 1 / 2)
    (h : InCut s gap t u) : energy gap t u ≤ 7 / gap ^ 2 := by
  obtain ⟨ht, ht', _, _, hw⟩ := inCut_bounds h
  obtain ⟨hwl, hwr⟩ := abs_lt.mp hw
  have ht2 : t ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 + t by linarith) (show 0 ≤ 1 - t by linarith)]
  have hw2 : (u - phase t u) ^ 2 ≤ 1 / 16 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 / 4 + (u - phase t u) by linarith)
      (show 0 ≤ 1 / 4 - (u - phase t u) by linarith)]
  have hg2 : 0 < gap ^ 2 := by positivity
  unfold energy
  field_simp
  have hp : gap ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 + gap by linarith) (show 0 ≤ 1 - gap by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hw2 hg2.le]

private lemma square_midpoint (x y z : R) (h : x + z = 2 * y) :
    x ^ 2 + z ^ 2 - 2 * y ^ 2 = (x - z) ^ 2 / 2 := by
  nlinarith [congrArg (fun t : R => t ^ 2) h]

set_option maxHeartbeats 650000 in
/-- The energy dominates squared distances for every modular midpoint triple. -/
theorem energy_midpoint {s gap tx ty tz ux uy uz : R} {i j : ℤ}
    (hg : 0 < gap) (hg' : gap < 1 / 2)
    (hx : InCut s gap tx ux) (hy : InCut s gap ty uy) (hz : InCut s gap tz uz)
    (ht : tx + tz - 2 * ty = (i : R)) (hu : ux + uz - 2 * uy = (j : R)) :
    (tx - tz) ^ 2 + (ux - uz) ^ 2 ≤ energy gap tx ux + energy gap tz uz - 2 * energy gap ty uy := by
  obtain ⟨htx, htx', hux, hux', _⟩ := inCut_bounds hx
  obtain ⟨hty, hty', _, _, hwy⟩ := inCut_bounds hy
  obtain ⟨htz, htz', huz, huz', _⟩ := inCut_bounds hz
  have hiL : (-2 : R) < (i : R) := by linarith
  have hiU : (i : R) < 2 := by linarith
  have hiL' : (-2 : ℤ) < i := by exact_mod_cast hiL
  have hiU' : i < (2 : ℤ) := by exact_mod_cast hiU
  have hd : (tx - tz) ^ 2 + (ux - uz) ^ 2 ≤ 2 := by
    linarith [sq_sub_bound' htx htx' htz htz', sq_sub_bound hux hux' huz huz']
  have hg2 : 0 < gap ^ 2 := by positivity
  have hg2' : gap ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 + gap by linarith) (show 0 ≤ 1 - gap by linarith)]
  have hlarge (hdt : gap ^ 2 / 2 ≤ tx ^ 2 + tz ^ 2 - 2 * ty ^ 2) :
      (tx - tz) ^ 2 + (ux - uz) ^ 2 ≤ energy gap tx ux + energy gap tz uz - 2 * energy gap ty uy := by
    have hc : 0 ≤ 6 / gap ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hdt hc
    have hconst : 6 / gap ^ 2 * (gap ^ 2 / 2) = 3 := by field_simp; norm_num
    rw [hconst, mul_sub, mul_add] at hmul
    obtain ⟨hwl, hwr⟩ := abs_lt.mp hwy
    have hw2 : (uy - phase ty uy) ^ 2 ≤ 1 / 16 := by
      nlinarith [mul_nonneg (show 0 ≤ 1 / 4 + (uy - phase ty uy) by linarith)
        (show 0 ≤ 1 / 4 - (uy - phase ty uy) by linarith)]
    unfold energy
    linarith [sq_nonneg (ux - phase tx ux), sq_nonneg (uz - phase tz uz)]
  have hcases : i = -1 ∨ i = 0 ∨ i = 1 := by omega
  rcases hcases with hi | hi | hi
  · exact (noUpwardWrap (inCut_inBlock hx) (inCut_inBlock hy) (inCut_inBlock hz)
      (by simpa [hi] using ht) hu).elim
  · have hmid : tx + tz = 2 * ty := by simp only [hi, Int.cast_zero] at ht; linarith
    have hts := square_midpoint tx ty tz hmid
    have hsame
        (hwmid : (ux - phase tx ux) + (uz - phase tz uz) = 2 * (uy - phase ty uy))
        (hphase : phase tx ux = phase tz uz) :
        (tx - tz) ^ 2 + (ux - uz) ^ 2 ≤ energy gap tx ux + energy gap tz uz - 2 * energy gap ty uy := by
      have hws := square_midpoint (ux - phase tx ux) (uy - phase ty uy) (uz - phase tz uz) hwmid
      rw [show (ux - phase tx ux) - (uz - phase tz uz) = ux - uz by rw [hphase]; ring] at hws
      have hcoef : 2 ≤ (6 / gap ^ 2 : R) := (le_div_iff₀ hg2).mpr (by linarith)
      have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (tx - tz))
      have herw :
          energy gap tx ux + energy gap tz uz - 2 * energy gap ty uy =
            (6 / gap ^ 2) * (tx ^ 2 + tz ^ 2 - 2 * ty ^ 2) +
              8 * ((ux - phase tx ux) ^ 2 + (uz - phase tz uz) ^ 2 -
                2 * (uy - phase ty uy) ^ 2) := by unfold energy; ring
      rw [herw, hts, hws]
      nlinarith [sq_nonneg (ux - uz)]
    by_cases hxl : tx < 1 / 2 <;> by_cases hzl : tz < 1 / 2
    · have hyl : ty < 1 / 2 := by linarith
      have hpx : phase tx ux = 0 := ite_eq_left hxl
      have hpy : phase ty uy = 0 := ite_eq_left hyl
      have hpz : phase tz uz = 0 := ite_eq_left hzl
      obtain ⟨hxl', hxr'⟩ := abs_lt.mp (cut_low hx hxl).1.2.2
      obtain ⟨hyl', hyr'⟩ := abs_lt.mp (cut_low hy hyl).1.2.2
      obtain ⟨hzl', hzr'⟩ := abs_lt.mp (cut_low hz hzl).1.2.2
      have hj := int_eq_zero_of_unit (R := R) (j := j)
        (by linarith [lowCap s tx, lowCap s ty, lowCap s tz])
        (by linarith [lowCap s tx, lowCap s ty, lowCap s tz])
      simp only [hj, Int.cast_zero] at hu
      apply hsame
      · simp only [hpx, hpy, hpz, sub_zero]; linarith
      · rw [hpx, hpz]
    · have h1 := (cut_low hx hxl).2
      have h2 := (cut_high hz hzl).1
      have hdist : gap ≤ tz - tx := by linarith
      have hsq : gap ^ 2 ≤ (tx - tz) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hdist) (show 0 ≤ tz - tx + gap by linarith)]
      apply hlarge
      linarith
    · have h1 := (cut_low hz hzl).2
      have h2 := (cut_high hx hxl).1
      have hdist : gap ≤ tx - tz := by linarith
      have hsq : gap ^ 2 ≤ (tx - tz) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hdist) (show 0 ≤ tx - tz + gap by linarith)]
      apply hlarge
      linarith
    · obtain ⟨hxt, hxp, hxu⟩ := cut_high hx hxl
      obtain ⟨hzt, hzp, hzu⟩ := cut_high hz hzl
      obtain ⟨_, hyp, hyu⟩ := cut_high hy (by linarith)
      obtain ⟨hp, hw⟩ := centered_midpoint_high hxp hyp hzp hxu hyu hzu (j := j) (by linarith)
      exact hsame hw hp
  · have hcast : (i : R) = 1 := by simp [hi]
    have hmid : tx + tz = 2 * (ty + 1 / 2) := by linarith
    have hts := square_midpoint tx (ty + 1 / 2) tz hmid
    apply hlarge
    nlinarith [sq_nonneg (tx - tz)]

end Energy

#print axioms energy_midpoint

end PairedArcs
