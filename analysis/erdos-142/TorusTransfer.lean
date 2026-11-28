import PairedArcs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! From the paired-arc energy to large progression-free subsets of integer intervals. -/

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace PairedArcs

noncomputable section

abbrev Block := UnitAddCircle × UnitAddCircle
abbrev Torus (m : ℕ) := Fin m → Block

local instance torusBorel (m : ℕ) : BorelSpace (Torus m) :=
  @Pi.borelSpace (Fin m) (fun _ => Block) _ _ _ _ _

local instance blockMeasurableAdd : MeasurableAdd Block :=
  ⟨fun _ => (continuous_const.add continuous_id).measurable,
   fun _ => (continuous_id.add continuous_const).measurable⟩

local instance torusMeasurableAdd (m : ℕ) : MeasurableAdd (Torus m) :=
  ⟨fun _ => (continuous_const.add continuous_id).measurable,
   fun _ => (continuous_id.add continuous_const).measurable⟩

local instance blockHaar : (volume : Measure Block).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

local instance torusHaar (m : ℕ) : (volume : Measure (Torus m)).IsAddHaarMeasure := by
  change (Measure.pi (fun _ : Fin m => (volume : Measure Block))).IsAddHaarMeasure
  exact Measure.pi.isAddHaarMeasure _


private def repr (left : ℝ) (x : UnitAddCircle) : ℝ :=
  (AddCircle.equivIoc 1 left x).val

private lemma coe_repr (a : ℝ) (x : UnitAddCircle) :
    (repr a x : UnitAddCircle) = x :=
  AddCircle.coe_equivIoc

@[fun_prop] private lemma measurable_repr (a : ℝ) : Measurable (repr a) :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 a).measurable

private lemma repr_coe {a x : ℝ} (hx : x ∈ Ioc a (a + 1)) :
    repr a (x : UnitAddCircle) = x := by
  have h : (AddCircle.equivIoc (1 : ℝ) a).symm ⟨x, hx⟩ = (x : UnitAddCircle) := rfl
  unfold repr
  rw [← h, Equiv.apply_symm_apply]

private def cutPlane (s gap : ℝ) : Set (ℝ × ℝ) := {p | InCut s gap p.1 p.2}

def block (s gap : ℝ) : Set Block :=
  (fun p => (repr 0 p.1, repr (-1 / 2) p.2)) ⁻¹' cutPlane s gap

private lemma cutPlane_measurable (s gap : ℝ) : MeasurableSet (cutPlane s gap) := by
  have hf : Measurable (fun p : ℝ × ℝ => lowWidth s p.1 / 2) := by
    unfold lowWidth
    fun_prop
  have hg : Measurable (fun p : ℝ × ℝ => highWidth s (p.1 - 1 / 2) / 4) := by
    unfold highWidth
    fun_prop
  have a (c : ℝ) : Measurable (fun _ : ℝ × ℝ => c) := measurable_const
  have t : Measurable (fun p : ℝ × ℝ => p.1) := measurable_fst
  have u : Measurable (fun p : ℝ × ℝ => p.2) := measurable_snd
  have hlow : MeasurableSet {p : ℝ × ℝ | Low s p.1 p.2 ∧ p.1 < 1 / 2 - gap} := by
    unfold Low
    exact ((measurableSet_lt (a 0) t).inter
      ((measurableSet_lt t (a (1 / 2))).inter
        (measurableSet_lt (continuous_abs.measurable.comp u) hf))).inter
      (measurableSet_lt t (a (1 / 2 - gap)))
  have hhigh (c : ℝ) : MeasurableSet {p : ℝ × ℝ | 1 / 2 < p.1 ∧ p.1 < 5 / 6 ∧
      |p.2 - c| < highWidth s (p.1 - 1 / 2) / 4} :=
    (measurableSet_lt (a (1 / 2)) t).inter
      ((measurableSet_lt t (a (5 / 6))).inter
        (measurableSet_lt (continuous_abs.measurable.comp (u.sub_const c)) hg))
  have hEq : cutPlane s gap =
      {p : ℝ × ℝ | Low s p.1 p.2 ∧ p.1 < 1 / 2 - gap} ∪
      ({p : ℝ × ℝ | 1 / 2 < p.1 ∧ p.1 < 5 / 6 ∧
          |p.2 - (-(1 / 4))| < highWidth s (p.1 - 1 / 2) / 4} ∪
       {p : ℝ × ℝ | 1 / 2 < p.1 ∧ p.1 < 5 / 6 ∧
          |p.2 - (1 / 4)| < highWidth s (p.1 - 1 / 2) / 4}) := by
    ext p
    change InCut s gap p.1 p.2 ↔ _
    simp only [InCut, High, mem_union, mem_ofPred_eq]
    constructor
    · rintro (hl | ⟨c, ht, ht', hu, hc | hc⟩)
      · exact Or.inl hl
      · exact Or.inr (Or.inl ⟨ht, ht', hc ▸ hu⟩)
      · exact Or.inr (Or.inr ⟨ht, ht', hc ▸ hu⟩)
    · rintro (hl | hh | hh)
      · exact Or.inl hl
      · exact Or.inr ⟨-(1 / 4), hh.1, hh.2.1, hh.2.2, Or.inl rfl⟩
      · exact Or.inr ⟨1 / 4, hh.1, hh.2.1, hh.2.2, Or.inr rfl⟩
  rw [hEq]
  exact hlow.union ((hhigh (-(1 / 4))).union (hhigh (1 / 4)))

theorem block_measurable (s gap : ℝ) : MeasurableSet (block s gap) :=
  (cutPlane_measurable s gap).preimage
    (((measurable_repr 0).comp measurable_fst).prodMk
      ((measurable_repr (-1 / 2)).comp measurable_snd))

private def blockEnergy (gap : ℝ) (p : Block) : ℝ :=
  energy gap (repr 0 p.1) (repr (-1 / 2) p.2)

@[fun_prop] private lemma blockEnergy_measurable (gap : ℝ) : Measurable (blockEnergy gap) := by
  have ht : Measurable (fun p : Block => repr 0 p.1) := (measurable_repr 0).comp measurable_fst
  have hu : Measurable (fun p : Block => repr (-1 / 2) p.2) :=
    (measurable_repr (-1 / 2)).comp measurable_snd
  have hp : Measurable (fun p : Block => phase (repr 0 p.1) (repr (-1 / 2) p.2)) := by
    unfold phase
    exact Measurable.ite (measurableSet_lt ht measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt hu measurable_const) measurable_const measurable_const)
  unfold blockEnergy energy
  exact (measurable_const.mul (ht.pow_const 2)).add
    (measurable_const.mul ((hu.sub hp).pow_const 2))

private lemma intCarry (a : ℝ) {x y z : UnitAddCircle} (h : x + z = y + y) :
    ∃ j : ℤ, repr a x + repr a z - 2 * repr a y = (j : ℝ) := by
  have he : ((repr a x + repr a z - (2 : ℕ) • repr a y : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_add, AddCircle.coe_nsmul, coe_repr, coe_repr, coe_repr]
    rw [two_nsmul, h, sub_self]
  obtain ⟨j, hj⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp he
  exact ⟨j, by simpa [zsmul_eq_mul, two_nsmul, two_mul] using hj.symm⟩

private lemma dist_repr_le (a : ℝ) (x z : UnitAddCircle) :
    dist x z ≤ |repr a x - repr a z| := by
  rw [dist_eq_norm, show x - z = ((repr a x - repr a z : ℝ) : UnitAddCircle)
    by rw [AddCircle.coe_sub, coe_repr, coe_repr], ← Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

private lemma blockEnergy_midpoint {s gap : ℝ} (hg : 0 < gap) (hg' : gap < 1 / 2)
    {x y z : Block} (hx : x ∈ block s gap) (hy : y ∈ block s gap) (hz : z ∈ block s gap)
    (h : x + z = y + y) :
    dist x.1 z.1 ^ 2 + dist x.2 z.2 ^ 2 ≤
      blockEnergy gap x + blockEnergy gap z - 2 * blockEnergy gap y := by
  obtain ⟨i, hi⟩ := intCarry 0 (congrArg Prod.fst h)
  obtain ⟨j, hj⟩ := intCarry (-1 / 2) (congrArg Prod.snd h)
  have e := energy_midpoint hg hg' hx hy hz hi hj
  have h1 := pow_le_pow_left₀ dist_nonneg (dist_repr_le 0 x.1 z.1) 2
  have h2 := pow_le_pow_left₀ dist_nonneg (dist_repr_le (-1 / 2) x.2 z.2) 2
  rw [sq_abs] at h1 h2
  exact (add_le_add h1 h2).trans e

private def tube (m : ℕ) (δ : ℝ) : Set (Torus m) :=
  univ.pi (fun _ => Metric.closedBall 0 δ ×ˢ Metric.closedBall 0 δ)

private lemma tube_measurable (m : ℕ) (δ : ℝ) : MeasurableSet (tube m δ) :=
  MeasurableSet.pi countable_univ (fun _ _ => measurableSet_closedBall.prod measurableSet_closedBall)

private lemma volume_tube (m : ℕ) {δ : ℝ} (hδ : 2 * δ ≤ 1) :
    volume (tube m δ) = ENNReal.ofReal (2 * δ) ^ (2 * m) := by
  unfold tube
  rw [volume_pi_pi]
  simp [Measure.volume_eq_prod, Measure.prod_prod, AddCircle.volume_closedBall, min_eq_right hδ,
    ← pow_two, ← pow_mul]

private lemma circle_nsmul_surj {j : ℕ} (hj : 0 < j) :
    Function.Surjective (fun x : UnitAddCircle => j • x) := by
  intro x
  refine ⟨((repr 0 x / (j : ℝ) : ℝ) : UnitAddCircle), ?_⟩
  change j • ((repr 0 x / (j : ℝ) : ℝ) : UnitAddCircle) = x
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul,
    mul_div_cancel₀ _ (show (j : ℝ) ≠ 0 by exact_mod_cast hj.ne')]
  exact coe_repr 0 x

private lemma torus_nsmul_measurePreserving (m : ℕ) {j : ℕ} (hj : 0 < j) :
    MeasurePreserving (fun x : Torus m => j • x) volume volume := by
  let f : Torus m →+ Torus m :=
    { toFun := fun x => j • x
      map_zero' := nsmul_zero j
      map_add' := fun x y => nsmul_add x y j }
  have hf : Continuous f := continuous_id.nsmul j
  have hsurj : Function.Surjective f := by
    intro y
    let c := circle_nsmul_surj hj
    refine ⟨fun i => ((c (y i).1).choose, (c (y i).2).choose), ?_⟩
    funext i
    exact Prod.ext ((c (y i).1).choose_spec) ((c (y i).2).choose_spec)
  exact AddMonoidHom.measurePreserving (f := f) hf hsurj rfl

end

end PairedArcs


namespace PairedArcs

noncomputable section

private lemma torus_volume_univ (m : ℕ) : volume (univ : Set (Torus m)) = 1 := by
  have hB : volume (univ : Set Block) = 1 := by
    rw [Measure.volume_eq_prod, ← univ_prod_univ, Measure.prod_prod]
    simp
  rw [← pi_univ, volume_pi_pi]
  simp [hB]

private lemma choose_slope {m N : ℕ} {δ : ℝ} (hδ : 2 * δ ≤ 1)
    (hsmall : (N : ℝ≥0∞) * ENNReal.ofReal (2 * δ) ^ (2 * m) < 1) :
    ∃ b : Torus m, ∀ j : ℕ, 0 < j → j ≤ N → j • b ∉ tube m δ := by
  let bad (j : Fin N) : Set (Torus m) := (fun b => (j.val + 1) • b) ⁻¹' tube m δ
  have hbad (j : Fin N) : volume (bad j) = ENNReal.ofReal (2 * δ) ^ (2 * m) :=
    ((torus_nsmul_measurePreserving m (j := j.val + 1) (by omega)).measure_preimage
      (tube_measurable m δ).nullMeasurableSet).trans (volume_tube m hδ)
  have hlt : volume (⋃ j, bad j) < 1 := calc
    volume (⋃ j, bad j) ≤ ∑' j, volume (bad j) := measure_iUnion_le _
    _ = (N : ℝ≥0∞) * ENNReal.ofReal (2 * δ) ^ (2 * m) := by
      simp [hbad, tsum_fintype, nsmul_eq_mul]
    _ < 1 := hsmall
  have hn : (⋃ j, bad j)ᶜ.Nonempty := by
    rw [nonempty_compl]
    intro h
    rw [h, torus_volume_univ] at hlt
    exact (lt_irrefl _ hlt)
  obtain ⟨b, hb⟩ := hn
  refine ⟨b, fun j hj hjN hjbad => hb ?_⟩
  have he : (j - 1) + 1 = j := by omega
  exact mem_iUnion.2 ⟨⟨j - 1, by omega⟩, by simpa [bad, he] using hjbad⟩

open Classical in
private def sample {m : ℕ} (N : ℕ) (S : Set (Torus m)) (b a : Torus m) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => a + n • b ∈ S)

open Classical in
private lemma sample_average {m : ℕ} {S : Set (Torus m)} (hs : MeasurableSet S)
    (N : ℕ) (b : Torus m) :
    ∃ a : Torus m, (N : ℝ≥0∞) * volume S ≤ ((sample N S b a).card : ℝ≥0∞) := by
  let J := Finset.Icc (1 : ℕ) N
  have hcard : J.card = N := by simp [J, Nat.card_Icc]
  let count (a : Torus m) := (sample N S b a).card
  let shift (n : ℕ) : Set (Torus m) := (fun a => a + n • b) ⁻¹' S
  let f (n : ℕ) : Torus m → ℝ≥0∞ := (shift n).indicator (fun _ => 1)
  have hshift (n : ℕ) : MeasurableSet (shift n) :=
    hs.preimage (measurable_id.add_const (n • b))
  have hf (n : ℕ) : Measurable (f n) := measurable_const.indicator (hshift n)
  have : (volume : Measure (Torus m)).IsAddLeftInvariant :=
    (torusHaar m).toIsAddLeftInvariant
  have hμ (n : ℕ) : volume (shift n) = volume S := by
    simpa only [shift, add_comm] using
      (measurePreserving_add_left (volume : Measure (Torus m)) (n • b)).measure_preimage
        hs.nullMeasurableSet
  have hc (a : Torus m) : (count a : ℝ≥0∞) = ∑ n ∈ J, f n a := by
    change ((J.filter (fun n => a + n • b ∈ S)).card : ℝ≥0∞) = ∑ n ∈ J, f n a
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    by_cases hn : a + n • b ∈ S <;> simp [f, shift, hn]
  have havg : (∫⁻ a, (count a : ℝ≥0∞)) = (N : ℝ≥0∞) * volume S := calc
    _ = ∫⁻ a, ∑ n ∈ J, f n a := lintegral_congr hc
    _ = ∑ n ∈ J, ∫⁻ a, f n a := lintegral_finsetSum J (fun n _ => hf n)
    _ = (N : ℝ≥0∞) * volume S := by
      simp [f, lintegral_indicator_const (hshift _), hμ, hcard, nsmul_eq_mul]
  have hbdd : BddAbove (range count) := by
    refine ⟨N, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact (Finset.card_filter_le _ _).trans_eq hcard
  obtain ⟨a, ha⟩ := Nat.sSup_mem (range_nonempty count) hbdd
  refine ⟨a, ?_⟩
  rw [← havg]
  calc
    _ ≤ ∫⁻ _ : Torus m, (count a : ℝ≥0∞) := by
      apply lintegral_mono
      intro x
      change (count x : ℝ≥0∞) ≤ (count a : ℝ≥0∞)
      exact_mod_cast ((le_csSup hbdd (mem_range_self x)).trans_eq ha.symm)
    _ = (count a : ℝ≥0∞) := by simp [torus_volume_univ]

def closeMidpoints {m : ℕ} (S : Set (Torus m)) (δ : ℝ) : Prop :=
  ∀ ⦃x y z : Torus m⦄, x ∈ S → y ∈ S → z ∈ S → x + z = y + y →
    ∀ i, dist (x i).1 (z i).1 < δ ∧ dist (x i).2 (z i).2 < δ

/-- Every progression among members of the finset has equal endpoints. -/
def ProgressionFree (A : Finset ℕ) : Prop :=
  ∀ ⦃x y z : ℕ⦄, x ∈ A → y ∈ A → z ∈ A → x + z = y + y → x = z

/-- The affine torus transfer, with an explicit sufficient bound on short returns. -/
theorem integer_transfer {m N : ℕ} {δ : ℝ} {S : Set (Torus m)}
    (hδ : 2 * δ ≤ 1) (hs : MeasurableSet S) (hc : closeMidpoints S δ)
    (hsmall : (N : ℝ≥0∞) * ENNReal.ofReal (2 * δ) ^ (2 * m) < 1) :
    ∃ A ⊆ Finset.Icc 1 N, ProgressionFree A ∧ (N : ℝ≥0∞) * volume S ≤ (A.card : ℝ≥0∞) := by
  classical
  obtain ⟨b, hb⟩ := choose_slope hδ hsmall
  obtain ⟨a, ha⟩ := sample_average hs N b
  let p (n : ℕ) := a + n • b
  let J := Finset.Icc (1 : ℕ) N
  have hsample : sample N S b a = J.filter (fun n => p n ∈ S) := rfl
  refine ⟨sample N S b a, by rw [hsample]; exact Finset.filter_subset _ _, ?_, ha⟩
  intro x y z hx hy hz h
  rw [hsample, Finset.mem_filter] at hx hy hz
  have hordered (x y z : ℕ) (hx : x ∈ J ∧ p x ∈ S)
      (hy : y ∈ J ∧ p y ∈ S) (hz : z ∈ J ∧ p z ∈ S) (h : x + z = y + y)
      (hxz : x < z) : False := by
    have hmod : p x + p z = p y + p y := calc
      _ = (a + a) + (x + z) • b := by simp only [p, add_nsmul]; abel
      _ = (a + a) + (y + y) • b := by rw [h]
      _ = _ := by simp only [p, add_nsmul]; abel
    have hdiff : p z - p x = (z - x) • b := by
      have hz' : z = x + (z - x) := by omega
      change (a + z • b) - (a + x • b) = (z - x) • b
      have hz'' := congrArg (fun n : ℕ => n • b) hz'
      rw [add_nsmul] at hz''
      rw [hz'']
      abel
    have hj : 0 < z - x := by omega
    have hj' : z - x ≤ N := by
      have hz' : z ≤ N := (Finset.mem_Icc.mp hz.1).2
      omega
    apply hb (z - x) hj hj'
    rw [← hdiff]
    intro i _
    obtain ⟨h1, h2⟩ := hc hx.2 hy.2 hz.2 hmod i
    refine ⟨?_, ?_⟩
    · change dist ((p z i).1 - (p x i).1) 0 ≤ δ
      rw [dist_zero_right, ← dist_eq_norm, dist_comm]
      exact h1.le
    · change dist ((p z i).2 - (p x i).2) 0 ≤ δ
      rw [dist_zero_right, ← dist_eq_norm, dist_comm]
      exact h2.le
  by_contra hne
  rcases lt_or_gt_of_ne hne with hxz | hzx
  · exact hordered x y z hx hy hz h hxz
  · exact hordered z y x hz hy hx (by omega) hzx

end

end PairedArcs


namespace PairedArcs

noncomputable section

private def productBlock (m : ℕ) (s gap : ℝ) : Set (Torus m) :=
  univ.pi (fun _ => block s gap)

private def productEnergy {m : ℕ} (gap : ℝ) (p : Torus m) : ℝ :=
  ∑ i, blockEnergy gap (p i)

private lemma measurable_productEnergy (m : ℕ) (gap : ℝ) :
    Measurable (productEnergy (m := m) gap) := by
  unfold productEnergy
  exact Finset.measurable_sum _ (fun i _ => (blockEnergy_measurable gap).comp (measurable_pi_apply i))

private lemma volume_productBlock (m : ℕ) (s gap : ℝ) :
    volume (productBlock m s gap) = volume (block s gap) ^ m := by
  simp [productBlock, volume_pi_pi]

private lemma productEnergy_bounds {m : ℕ} {s gap : ℝ} (hg : 0 < gap) (hg' : gap < 1 / 2)
    {x : Torus m} (hx : x ∈ productBlock m s gap) :
    0 ≤ productEnergy gap x ∧ productEnergy gap x ≤ (m : ℝ) * (7 / gap ^ 2) := by
  constructor
  · exact Finset.sum_nonneg (fun i _ => energy_nonneg gap _ _)
  · calc
      productEnergy gap x ≤ ∑ _i : Fin m, (7 / gap ^ 2 : ℝ) :=
        Finset.sum_le_sum (fun i _ => energy_le hg hg' (hx i (mem_univ i)))
      _ = _ := by simp [nsmul_eq_mul]

private lemma energy_slice {m K : ℕ} {s gap δ : ℝ}
    (hg : 0 < gap) (hg' : gap < 1 / 2) (hδ : 0 < δ)
    (hK : (m : ℝ) * (7 / gap ^ 2) < (K : ℝ) * (δ ^ 2 / 3)) :
    ∃ S : Set (Torus m), MeasurableSet S ∧
      volume (block s gap) ^ m ≤ (K : ℝ≥0∞) * volume S ∧ closeMidpoints S δ := by
  classical
  let W := productBlock m s gap
  let F := productEnergy (m := m) gap
  let w := δ ^ 2 / 3
  have hw : 0 < w := by dsimp [w]; positivity
  have hKpos : 0 < K := by
    by_contra! hnp
    have hz : K = 0 := by omega
    rw [hz, Nat.cast_zero, zero_mul] at hK
    have hnn : (0 : ℝ) ≤ (m : ℝ) * (7 / gap ^ 2) := by positivity
    exact (not_lt_of_ge hnn) hK
  have hW : MeasurableSet W :=
    MeasurableSet.pi countable_univ (fun _ _ => block_measurable s gap)
  let bins (i : Fin K) : Set (Torus m) :=
    W ∩ F ⁻¹' Ico ((i.val : ℝ) * w) (((i.val : ℝ) + 1) * w)
  have hbins (i : Fin K) : MeasurableSet (bins i) :=
    hW.inter (measurableSet_Ico.preimage (measurable_productEnergy m gap))
  have hcover : W ⊆ ⋃ i, bins i := by
    intro p hp
    obtain ⟨ha, hb⟩ := productEnergy_bounds hg hg' hp
    have ha' : 0 ≤ F p / w := div_nonneg ha hw.le
    have hb' : F p / w < (K : ℝ) := (div_lt_iff₀ hw).2 (hb.trans_lt hK)
    let j := ⌊F p / w⌋₊
    have hleft : (j : ℝ) ≤ F p / w := Nat.floor_le ha'
    have hright : F p / w < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hj : j < K := by exact_mod_cast hleft.trans_lt hb'
    exact mem_iUnion.2 ⟨⟨j, hj⟩, hp, (le_div_iff₀ hw).1 hleft, (div_lt_iff₀ hw).1 hright⟩
  have hex : (Finset.univ : Finset (Fin K)).Nonempty :=
    ⟨⟨0, hKpos⟩, Finset.mem_univ _⟩
  obtain ⟨largest, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => volume (bins i)) hex
  refine ⟨bins largest, hbins largest, ?_, ?_⟩
  · rw [← volume_productBlock]
    calc
      volume W ≤ volume (⋃ i, bins i) := measure_mono hcover
      _ ≤ ∑' i, volume (bins i) := measure_iUnion_le _
      _ = ∑ i, volume (bins i) := tsum_fintype _
      _ ≤ ∑ _i : Fin K, volume (bins largest) :=
        Finset.sum_le_sum (fun i hi => hmax i hi)
      _ = _ := by simp [nsmul_eq_mul]
  · intro x y z hx hy hz h i
    let pDist (p q : Torus m) (j : Fin m) : ℝ :=
      dist (p j).1 (q j).1 ^ 2 + dist (p j).2 (q j).2 ^ 2
    have hj (j : Fin m) :
        pDist x z j ≤ blockEnergy gap (x j) + blockEnergy gap (z j) -
          2 * blockEnergy gap (y j) :=
      blockEnergy_midpoint hg hg' (hx.1 j (mem_univ j)) (hy.1 j (mem_univ j))
        (hz.1 j (mem_univ j)) (congrFun h j)
    have hsum : ∑ j, pDist x z j ≤ F x + F z - 2 * F y := by
      simpa only [F, productEnergy, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        using (Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hj j))
    have hsingle : pDist x z i ≤ ∑ j, pDist x z j :=
      Finset.single_le_sum (fun j _ => by dsimp [pDist]; positivity) (Finset.mem_univ i)
    have hwin : F x + F z - 2 * F y < δ ^ 2 := by
      have h1 : F x < ((largest.val : ℝ) + 1) * w := hx.2.2
      have h2 : F y ≥ (largest.val : ℝ) * w := hy.2.1
      have h3 : F z < ((largest.val : ℝ) + 1) * w := hz.2.2
      have hw' : w = δ ^ 2 / 3 := rfl
      nlinarith
    have hp := hsingle.trans_lt (hsum.trans_lt hwin)
    dsimp [pDist] at hp
    constructor
    · by_contra! h
      have hs := pow_le_pow_left₀ hδ.le h 2
      linarith [sq_nonneg (dist (x i).2 (z i).2)]
    · by_contra! h
      have hs := pow_le_pow_left₀ hδ.le h 2
      linarith [sq_nonneg (dist (x i).1 (z i).1)]

/-- Lower bound for the integer construction in terms of the exact torus-block measure.
    K bounds the number of energy slices, and δ sets the allowable midpoint distance. -/
theorem pairedArcs_integer_bound {m N K : ℕ} {s gap δ : ℝ}
    (hg : 0 < gap) (hg' : gap < 1 / 2) (hδ : 0 < δ) (hδ' : 2 * δ ≤ 1)
    (hK : (m : ℝ) * (7 / gap ^ 2) < (K : ℝ) * (δ ^ 2 / 3))
    (hsmall : (N : ℝ≥0∞) * ENNReal.ofReal (2 * δ) ^ (2 * m) < 1) :
    ∃ A ⊆ Finset.Icc 1 N, ProgressionFree A ∧
      (N : ℝ≥0∞) * volume (block s gap) ^ m ≤ (K : ℝ≥0∞) * (A.card : ℝ≥0∞) := by
  obtain ⟨S, hS, hm, hc⟩ := energy_slice hg hg' hδ hK
  obtain ⟨A, hA, hf, ha⟩ := integer_transfer hδ' hS hc hsmall
  refine ⟨A, hA, hf, ?_⟩
  calc
    _ ≤ (N : ℝ≥0∞) * ((K : ℝ≥0∞) * volume S) := by gcongr
    _ = (K : ℝ≥0∞) * ((N : ℝ≥0∞) * volume S) := by ac_rfl
    _ ≤ _ := by gcongr

#print axioms pairedArcs_integer_bound

end

end PairedArcs


namespace PairedArcs

noncomputable section

private lemma continuous_lowWidth (s : ℝ) : Continuous (lowWidth s) := by
  unfold lowWidth
  fun_prop

private lemma continuous_highWidth (s : ℝ) : Continuous (highWidth s) := by
  unfold highWidth
  fun_prop

private lemma volume_plane_eq_block (s gap : ℝ) :
    volume (block s gap) = volume (cutPlane s gap) := by
  let q : ℝ × ℝ → Block := Prod.map (fun (x : ℝ) => (x : UnitAddCircle))
    (fun (x : ℝ) => (x : UnitAddCircle))
  have hq : MeasurePreserving q
      ((volume.restrict (Ioc (0 : ℝ) (0 + 1))).prod
        (volume.restrict (Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)))) volume := by
    rw [Measure.volume_eq_prod]
    exact (UnitAddCircle.measurePreserving_mk 0).prod (UnitAddCircle.measurePreserving_mk (-1 / 2))
  rw [← hq.measure_preimage (block_measurable s gap).nullMeasurableSet, Measure.prod_restrict,
    Measure.restrict_apply ((block_measurable s gap).preimage hq.measurable)]
  congr 1
  ext p
  constructor
  · rintro ⟨hp, hbox⟩
    change InCut s gap (repr 0 (p.1 : UnitAddCircle)) (repr (-1 / 2) (p.2 : UnitAddCircle)) at hp
    rwa [repr_coe hbox.1, repr_coe hbox.2] at hp
  · intro hp
    change InCut s gap p.1 p.2 at hp
    obtain ⟨ht, ht', hu, hu', _⟩ := inCut_bounds hp
    have hb₁ : p.1 ∈ Ioc (0 : ℝ) (0 + 1) := ⟨ht, by linarith⟩
    have hb₂ : p.2 ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := ⟨by linarith, by linarith⟩
    refine ⟨?_, hb₁, hb₂⟩
    change InCut s gap (repr 0 (p.1 : UnitAddCircle)) (repr (-1 / 2) (p.2 : UnitAddCircle))
    rwa [repr_coe hb₁, repr_coe hb₂]

private lemma nonneg_lowWidth {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 3 / 2) (ht : 0 ≤ t) :
    0 ≤ lowWidth s t := by
  unfold lowWidth
  exact le_min (by norm_num) (by linarith [mul_nonneg hs ht])

private lemma nonneg_highWidth {s v : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v) (hv' : v ≤ 1 / 3) :
    0 ≤ highWidth s v := by
  unfold highWidth
  refine le_min (by positivity) (le_min (by norm_num) ?_)
  nlinarith [mul_nonneg hs (sub_nonneg.mpr hv')]

private lemma cutFiber {s gap : ℝ} (hs : 0 ≤ s) (hg : 0 ≤ gap) (t : ℝ) :
    volume (Prod.mk t ⁻¹' cutPlane s gap) =
      (Ioo (0 : ℝ) (1 / 2 - gap)).indicator (fun x => ENNReal.ofReal (lowWidth s x)) t +
      (Ioo (1 / 2 : ℝ) (5 / 6)).indicator (fun x => ENNReal.ofReal (highWidth s (x - 1 / 2))) t := by
  classical
  let h := highWidth s (t - 1 / 2)
  by_cases hl : t ∈ Ioo (0 : ℝ) (1 / 2 - gap)
  · have ht : t < 1 / 2 := by linarith [hl.2]
    have hn : t ∉ Ioo (1 / 2 : ℝ) (5 / 6) := fun hh => (not_lt_of_gt hh.1) ht
    have hset : Prod.mk t ⁻¹' cutPlane s gap =
        Ioo (-(lowWidth s t / 2)) (lowWidth s t / 2) := by
      ext u
      change InCut s gap t u ↔ _
      constructor
      · rintro (⟨⟨_, _, hu⟩, _⟩ | ⟨_, h, _, _, _⟩)
        · exact abs_lt.mp hu
        · exact (not_lt_of_gt h ht).elim
      · intro hu
        exact Or.inl ⟨⟨hl.1, ht, abs_lt.mpr hu⟩, hl.2⟩
    rw [indicator_of_mem hl, indicator_of_notMem hn, add_zero, hset, Real.volume_Ioo]
    congr 1
    ring
  · rw [indicator_of_notMem hl, zero_add]
    by_cases hh : t ∈ Ioo (1 / 2 : ℝ) (5 / 6)
    · rw [indicator_of_mem hh]
      let I (c : ℝ) := Ioo (c - h / 4) (c + h / 4)
      have hset : Prod.mk t ⁻¹' cutPlane s gap = I (-(1 / 4)) ∪ I (1 / 4) := by
        ext u
        change InCut s gap t u ↔ _
        have hI (c : ℝ) : u ∈ I c ↔ |u - c| < h / 4 := by
          simp only [I, mem_Ioo, abs_lt]
          constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
        rw [mem_union, hI, hI]
        constructor
        · rintro (⟨⟨ht, _, _⟩, hgap⟩ | ⟨c, _, _, hu, hc | hc⟩)
          · exact (hl ⟨ht, hgap⟩).elim
          · exact Or.inl (hc ▸ hu)
          · exact Or.inr (hc ▸ hu)
        · rintro (hu | hu)
          · exact Or.inr ⟨-(1 / 4), hh.1, hh.2, hu, Or.inl rfl⟩
          · exact Or.inr ⟨1 / 4, hh.1, hh.2, hu, Or.inr rfl⟩
      have hcap : h ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hd : Disjoint (I (-(1 / 4))) (I (1 / 4)) := by
        refine disjoint_left.2 (fun u hu hv => ?_)
        have h1 : u < -(1 / 4) + h / 4 := hu.2
        have h2 : 1 / 4 - h / 4 < u := hv.1
        linarith
      have h0 : 0 ≤ h := nonneg_highWidth hs (by linarith [hh.1]) (by linarith [hh.2])
      rw [hset, measure_union hd (measurableSet_Ioo : MeasurableSet (I (1 / 4)))]
      simp only [I, Real.volume_Ioo]
      have h1 : (-(1 / 4) + h / 4) - (-(1 / 4) - h / 4) = h / 2 := by ring
      have h2 : (1 / 4 + h / 4) - (1 / 4 - h / 4) = h / 2 := by ring
      rw [h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    · rw [indicator_of_notMem hh]
      have hset : Prod.mk t ⁻¹' cutPlane s gap = ∅ := by
        ext u
        change InCut s gap t u ↔ False
        constructor
        · rintro (⟨⟨ht, _, _⟩, hgap⟩ | ⟨_, h1, h2, _, _⟩)
          · exact hl ⟨ht, hgap⟩
          · exact hh ⟨h1, h2⟩
        · exact False.elim
      rw [hset, measure_empty]

private lemma ofReal_intervalIntegral {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a ≤ b) (h0 : ∀ x ∈ Ioo a b, 0 ≤ f x) :
    (∫⁻ x in Ioo a b, ENNReal.ofReal (f x)) = ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le hab, ← restrict_Ioo_eq_restrict_Ioc,
    ofReal_integral_eq_lintegral_ofReal]
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp (hf.intervalIntegrable a b))
  · change ∀ᵐ x ∂(volume.restrict (Ioo a b)), 0 ≤ f x
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall h0

private lemma cut_volume_integrals {s gap : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 3 / 2)
    (hg : 0 ≤ gap) (hg' : gap ≤ 1 / 6) :
    volume (block s gap) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..(1 / 2 - gap), lowWidth s t) +
      ENNReal.ofReal (∫ t in (1 / 2 : ℝ)..(5 / 6), highWidth s (t - 1 / 2)) := by
  rw [volume_plane_eq_block, Measure.volume_eq_prod, Measure.prod_apply (cutPlane_measurable s gap)]
  let f : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) (1 / 2 - gap)).indicator
    (fun x => ENNReal.ofReal (lowWidth s x))
  let g : ℝ → ℝ≥0∞ := (Ioo (1 / 2 : ℝ) (5 / 6)).indicator
    (fun x => ENNReal.ofReal (highWidth s (x - 1 / 2)))
  have hHigh : Continuous (fun t : ℝ => highWidth s (t - 1 / 2)) :=
    (continuous_highWidth s).comp (continuous_id.sub continuous_const)
  have hF : Measurable f :=
    ((continuous_lowWidth s).measurable.ennreal_ofReal).indicator measurableSet_Ioo
  calc
    _ = ∫⁻ t, f t + g t := lintegral_congr (cutFiber hs hg)
    _ = (∫⁻ t, f t) + (∫⁻ t, g t) := lintegral_add_left hF g
    _ = _ := by
      dsimp only [f, g]
      rw [lintegral_indicator measurableSet_Ioo, lintegral_indicator measurableSet_Ioo,
        ofReal_intervalIntegral (continuous_lowWidth s) (by linarith)
          (fun x hx => nonneg_lowWidth hs hs' hx.1.le),
        ofReal_intervalIntegral hHigh
          (by norm_num) (fun x hx => nonneg_highWidth hs (by linarith [hx.1])
            (by linarith [hx.2]))]

end

end PairedArcs


namespace PairedArcs

noncomputable section

private lemma affineIntegral (a b c d : ℝ) :
    (∫ x in a..b, c + d * x) = c * (b - a) + d * (b ^ 2 - a ^ 2) / 2 := by
  have hc : Continuous (fun _ : ℝ => c) := continuous_const
  have hd : Continuous (fun x : ℝ => d * x) := by fun_prop
  rw [intervalIntegral.integral_add (hc.intervalIntegrable a b) (hd.intervalIntegrable a b),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_id, smul_eq_mul]
  ring

private lemma lowIntegral {s gap : ℝ} (hs : 0 ≤ s) (hg : gap ≤ 1 / 6) :
    (∫ t in (0 : ℝ)..(1 / 2 - gap), lowWidth s t) = 1 / 4 - s / 18 - gap / 2 := by
  have hi := continuous_lowWidth s
  have htime : (1 / 3 : ℝ) ≤ 1 / 2 - gap := by linarith
  have hl : (∫ t in (0 : ℝ)..(1 / 3), lowWidth s t) =
      ∫ t in (0 : ℝ)..(1 / 3), (1 / 2 - s / 3) + s * t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    intro t ht
    unfold lowWidth
    apply min_eq_right
    nlinarith [mul_nonneg hs (sub_nonneg.mpr ht.2)]
  have hr : (∫ t in (1 / 3 : ℝ)..(1 / 2 - gap), lowWidth s t) =
      ∫ _ in (1 / 3 : ℝ)..(1 / 2 - gap), (1 / 2 : ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le htime]
    intro t ht
    unfold lowWidth
    apply min_eq_left
    nlinarith [mul_nonneg hs (sub_nonneg.mpr ht.1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable 0 (1 / 3))
    (hi.intervalIntegrable (1 / 3) (1 / 2 - gap)), hl, hr,
    affineIntegral, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma highIntegral {s : ℝ} (hs : 1 ≤ s) (hs' : s ≤ 3 / 2) :
    (∫ t in (1 / 2 : ℝ)..(5 / 6), highWidth s (t - 1 / 2)) =
      1 / 4 - s / 36 - 1 / (8 * s) := by
  let r : ℝ := 1 / (4 * s)
  let a : ℝ := 1 / 3 + r
  let b : ℝ := 5 / 6 - r
  have hpos : 0 < s := by linarith
  have hrlo : (1 / 6 : ℝ) ≤ r := (le_div_iff₀ (by positivity : 0 < 4 * s)).mpr (by linarith)
  have hrhi : r ≤ 1 / 4 := (div_le_iff₀ (by positivity : 0 < 4 * s)).mpr (by linarith)
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have ha : (1 / 2 : ℝ) ≤ a := by dsimp [a]; linarith
  have hb : b ≤ 5 / 6 := by dsimp [b]; linarith
  have hsr : s * r = 1 / 4 := by dsimp [r]; field_simp
  have hincLo {t : ℝ} (ht : a ≤ t) : 1 / 2 ≤ s / 3 + 2 * s * (t - 1 / 2) := by
    have h := mul_nonneg hpos.le (sub_nonneg.mpr ht)
    dsimp [a] at h
    nlinarith
  have hincHi {t : ℝ} (ht : t ≤ a) : s / 3 + 2 * s * (t - 1 / 2) ≤ 1 / 2 := by
    have h := mul_nonneg hpos.le (sub_nonneg.mpr ht)
    dsimp [a] at h
    nlinarith
  have hdecLo {t : ℝ} (ht : t ≤ b) : 1 / 2 ≤ 2 * s / 3 - 2 * s * (t - 1 / 2) := by
    have h := mul_nonneg hpos.le (sub_nonneg.mpr ht)
    dsimp [b] at h
    nlinarith
  have hdecHi {t : ℝ} (ht : b ≤ t) : 2 * s / 3 - 2 * s * (t - 1 / 2) ≤ 1 / 2 := by
    have h := mul_nonneg hpos.le (sub_nonneg.mpr ht)
    dsimp [b] at h
    nlinarith
  have hfirst : (∫ t in (1 / 2 : ℝ)..a, highWidth s (t - 1 / 2)) =
      ∫ t in (1 / 2 : ℝ)..a, -2 * s / 3 + (2 * s) * t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha]
    intro t ht
    dsimp only [highWidth]
    rw [min_eq_left (hdecLo (ht.2.trans hab)), min_eq_left (hincHi ht.2)]
    ring
  have hmid : (∫ t in a..b, highWidth s (t - 1 / 2)) = ∫ _ in a..b, (1 / 2 : ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro t ht
    dsimp only [highWidth]
    rw [min_eq_left (hdecLo ht.2), min_eq_right (hincLo ht.1)]
  have hlast : (∫ t in b..(5 / 6), highWidth s (t - 1 / 2)) =
      ∫ t in b..(5 / 6), 5 * s / 3 + (-2 * s) * t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hb]
    intro t ht
    dsimp only [highWidth]
    rw [min_eq_right (hdecHi ht.1), min_eq_right ((hdecHi ht.1).trans (hincLo (hab.trans ht.1)))]
    ring
  have hInt : Continuous (fun t => highWidth s (t - 1 / 2)) :=
    (continuous_highWidth s).comp (continuous_id.sub continuous_const)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hInt.intervalIntegrable (1 / 2) b)
    (hInt.intervalIntegrable b (5 / 6)),
    ← intervalIntegral.integral_add_adjacent_intervals (hInt.intervalIntegrable (1 / 2) a)
      (hInt.intervalIntegrable a b),
    hfirst, hmid, hlast, affineIntegral, intervalIntegral.integral_const, smul_eq_mul,
    affineIntegral]
  dsimp [a, b, r]
  field_simp
  ring

/-- Exact Haar area of the cut block throughout the slope interval used in the construction. -/
theorem pairedArcs_block_area {s gap : ℝ} (hs : 1 ≤ s) (hs' : s ≤ 3 / 2)
    (hg : 0 ≤ gap) (hg' : gap ≤ 1 / 6) :
    volume (block s gap) =
      ENNReal.ofReal (1 / 2 - s / 12 - 1 / (8 * s) - gap / 2) := by
  rw [cut_volume_integrals (by linarith : 0 ≤ s) hs' hg hg']
  have hl : 0 ≤ ∫ x in (0 : ℝ)..(1 / 2 - gap), lowWidth s x := by
    apply intervalIntegral.integral_nonneg (by linarith)
    exact fun t ht => nonneg_lowWidth (by linarith) hs' ht.1
  have hh : 0 ≤ ∫ x in (1 / 2 : ℝ)..(5 / 6), highWidth s (x - 1 / 2) := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    exact fun t ht => nonneg_highWidth (by linarith) (by linarith [ht.1]) (by linarith [ht.2])
  rw [← ENNReal.ofReal_add hl hh, lowIntegral (by linarith : 0 ≤ s) hg', highIntegral hs hs']
  congr 1
  ring

#print axioms pairedArcs_block_area

end

end PairedArcs


namespace PairedArcs

noncomputable section

def pairedArea : ℝ := (6 - Real.sqrt 6) / 12

private def optimalSlope : ℝ := Real.sqrt 6 / 2

theorem pairedArea_gt : (7 / 24 : ℝ) < pairedArea := by
  have h := Real.sqrt_nonneg 6
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (6 : ℝ))
  unfold pairedArea
  by_contra! hn
  nlinarith [mul_nonneg (show 0 ≤ Real.sqrt 6 - 5 / 2 by linarith)
    (show 0 ≤ Real.sqrt 6 + 5 / 2 by linarith)]

private lemma pairedArea_pos : 0 < pairedArea := by linarith [pairedArea_gt]

private lemma pairedArea_lt_one : pairedArea < 1 := by
  unfold pairedArea
  linarith [Real.sqrt_nonneg 6]

theorem optimalBlock_area {gap : ℝ} (hg : 0 ≤ gap) (hg' : gap ≤ 1 / 6) :
    volume (block optimalSlope gap) = ENNReal.ofReal (pairedArea - gap / 2) := by
  have hs0 : 0 ≤ optimalSlope := div_nonneg (Real.sqrt_nonneg 6) (by norm_num)
  have hs2 : optimalSlope ^ 2 = 3 / 2 := by
    unfold optimalSlope
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (6 : ℝ))]
  have hs : 1 ≤ optimalSlope := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ 1 - optimalSlope by linarith)
      (show 0 ≤ 1 + optimalSlope by linarith)]
  have hs' : optimalSlope ≤ 3 / 2 := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ optimalSlope - 3 / 2 by linarith)
      (show 0 ≤ optimalSlope + 3 / 2 by linarith)]
  have hsdiv : 1 / (8 * optimalSlope) = optimalSlope / 12 := by
    apply (div_eq_iff (by positivity : 8 * optimalSlope ≠ 0)).2
    nlinarith
  rw [pairedArcs_block_area hs hs' hg hg', hsdiv]
  congr 1
  unfold optimalSlope pairedArea
  ring

private lemma area_pow_cut {m : ℕ} (hm : 0 < m) :
    pairedArea ^ m ≤ 2 * (pairedArea - (1 / (8 * (m : ℝ))) / 2) ^ m := by
  have hAlpha := pairedArea_pos
  let gap : ℝ := 1 / (8 * (m : ℝ))
  let b : ℝ := 1 - gap / (2 * pairedArea)
  have hmp : 0 < (m : ℝ) := by exact_mod_cast hm
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hg : 0 < gap := by dsimp [gap]; positivity
  have hG : gap ≤ 1 / 8 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hb : 0 ≤ b := by
    dsimp only [b]
    linarith [(div_le_iff₀ (by positivity : 0 < 2 * pairedArea)).2
      (show gap ≤ 1 * (2 * pairedArea) by linarith [pairedArea_gt])]
  have hbern := one_add_mul_sub_le_pow (a := b) (by linarith : -1 ≤ b) m
  have hfrac : (m : ℝ) * (gap / (2 * pairedArea)) = 1 / (16 * pairedArea) := by
    dsimp [gap]
    field_simp [hAlpha.ne']
    norm_num
  have hfracle : 1 / (16 * pairedArea) ≤ (1 / 2 : ℝ) :=
    (div_le_iff₀ (by positivity)).2 (by linarith [pairedArea_gt])
  have hbpow : 1 / 2 ≤ b ^ m := by
    have hlin : 1 + (m : ℝ) * (b - 1) = 1 - 1 / (16 * pairedArea) := by
      dsimp only [b]
      linarith [hfrac]
    rw [hlin] at hbern
    linarith
  have he : pairedArea * b = pairedArea - gap / 2 := by
    dsimp only [b]
    field_simp [hAlpha.ne']
  have h := mul_le_mul_of_nonneg_left hbpow (pow_nonneg pairedArea_pos.le m)
  rw [← mul_pow, he] at h
  exact (by change pairedArea ^ m ≤ 2 * (pairedArea - gap / 2) ^ m; linarith)

/-- An explicit integer lower bound for every positive block count and interval length.
    The factor N raised to 1/m is the cost of the thin energy slice. -/
theorem pairedArcs_finite_bound {m N : ℕ} (hm : 0 < m) (hN : 0 < N) :
    ∃ A ⊆ Finset.Icc 1 N, ProgressionFree A ∧
      (N : ℝ) * pairedArea ^ m ≤
        (44000 * (m : ℝ) ^ 3 * (N : ℝ) ^ (1 / (m : ℝ))) * (A.card : ℝ) := by
  have hM : 0 < (m : ℝ) := by exact_mod_cast hm
  have hM1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  let p : ℝ := (N : ℝ) ^ (1 / (2 * (m : ℝ)))
  let q : ℝ := (N : ℝ) ^ (1 / (m : ℝ))
  let gap : ℝ := 1 / (8 * (m : ℝ))
  let δ : ℝ := 1 / (4 * p)
  let B : ℝ := 21504 * (m : ℝ) ^ 3 * q
  let K : ℕ := ⌊B⌋₊ + 1
  have hp1 : 1 ≤ p := Real.one_le_rpow hN1 (by positivity)
  have hp : 0 < p := by linarith
  have hq : 1 ≤ q := Real.one_le_rpow hN1 (by positivity)
  have hp2 : p ^ (2 : ℕ) = q := by
    dsimp only [p, q]
    rw [← Real.rpow_mul_natCast hNr.le]
    congr 1
    push_cast
    field_simp
  have hpPow : p ^ (2 * m) = (N : ℝ) := by
    dsimp only [p]
    rw [← Real.rpow_mul_natCast hNr.le]
    have he : (1 / (2 * (m : ℝ))) * ↑(2 * m) = 1 := by
      push_cast
      field_simp
    rw [he, Real.rpow_one]
  have hgp : 0 < gap := by dsimp [gap]; positivity
  have hg : gap ≤ 1 / 8 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : 2 * δ ≤ 1 := by
    have : δ ≤ 1 / 4 := (div_le_iff₀ (by positivity)).2 (by linarith)
    linarith
  have hδp : 2 * δ = (1 / 2) / p := by dsimp [δ]; field_simp; ring
  have hsmallReal : (N : ℝ) * (2 * δ) ^ (2 * m) < 1 := by
    rw [hδp, div_pow, hpPow]
    have he : (N : ℝ) * ((1 / 2 : ℝ) ^ (2 * m) / (N : ℝ)) =
        (1 / 2 : ℝ) ^ (2 * m) := by field_simp
    rw [he]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hsmall : (N : ℝ≥0∞) * ENNReal.ofReal (2 * δ) ^ (2 * m) < 1 := by
    simpa [ENNReal.ofReal_mul hNr.le, ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * δ)] using
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2 hsmallReal
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hKlo : B < (K : ℝ) := by
    dsimp [K]
    push_cast
    exact Nat.lt_floor_add_one B
  have hKhi : (K : ℝ) ≤ B + 1 := by
    dsimp [K]
    push_cast
    linarith [Nat.floor_le hB0]
  have hqw : q * (δ ^ 2 / 3) = 1 / 48 := by
    rw [← hp2]
    dsimp [δ]
    field_simp
    ring
  have hEQ : B * (δ ^ 2 / 3) = (m : ℝ) * (7 / gap ^ 2) := by
    calc
      _ = 21504 * (m : ℝ) ^ 3 * (q * (δ ^ 2 / 3)) := by dsimp [B]; ring
      _ = _ := by rw [hqw]; dsimp [gap]; field_simp; ring
  have hBound : (m : ℝ) * (7 / gap ^ 2) < (K : ℝ) * (δ ^ 2 / 3) :=
    hEQ ▸ mul_lt_mul_of_pos_right hKlo (by positivity)
  obtain ⟨A, hA, hfree, hcount⟩ := pairedArcs_integer_bound (m := m) (N := N)
    (s := optimalSlope) hgp (by linarith) hδ hδ' hBound hsmall
  rw [optimalBlock_area hgp.le (by linarith)] at hcount
  have ha' : 0 ≤ pairedArea - gap / 2 := by linarith [pairedArea_gt]
  have hcountR : (N : ℝ) * (pairedArea - gap / 2) ^ m ≤ (K : ℝ) * (A.card : ℝ) := by
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ha'] using
      ENNReal.toReal_mono (by finiteness) hcount
  have hpowQ : 1 ≤ (m : ℝ) ^ 3 * q :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) hq
  have hcoef : 2 * (K : ℝ) ≤ 44000 * (m : ℝ) ^ 3 * q := by
    dsimp [B] at hKhi
    nlinarith
  refine ⟨A, hA, hfree, ?_⟩
  calc
    _ ≤ (N : ℝ) * (2 * (pairedArea - gap / 2) ^ m) :=
      mul_le_mul_of_nonneg_left (area_pow_cut hm) hNr.le
    _ ≤ 2 * ((K : ℝ) * (A.card : ℝ)) := by linarith [hcountR]
    _ = (2 * (K : ℝ)) * (A.card : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by positivity)

#print axioms pairedArcs_finite_bound

end

end PairedArcs


namespace PairedArcs

noncomputable section

/-- The improved coefficient of the square root of the natural logarithm. -/
def pairedExponent : ℝ := 2 * Real.sqrt (-Real.log pairedArea)

theorem pairedExponent_eq :
    pairedExponent = 2 * Real.sqrt (Real.log (1 / pairedArea)) := by
  rw [pairedExponent, one_div, Real.log_inv]

theorem pairedExponent_lt_published :
    pairedExponent < 2 * Real.sqrt (Real.log (24 / 7 : ℝ)) := by
  have hr : (0 : ℝ) < 7 / 24 := by norm_num
  have h := Real.log_lt_log hr pairedArea_gt
  have hc : -(Real.log (7 / 24 : ℝ)) = Real.log (24 / 7 : ℝ) := by
    rw [← Real.log_inv]
    congr 1
    norm_num
  have hlog : -Real.log pairedArea < Real.log (24 / 7 : ℝ) := by linarith
  have hcmp := Real.sqrt_lt_sqrt (neg_nonneg.mpr (Real.log_neg pairedArea_pos pairedArea_lt_one).le) hlog
  unfold pairedExponent
  linarith

/-- The numerical lower bound announced in the proof note.
    The threshold log N ≥ 1 gives the stated sufficiently-large range. -/
theorem pairedArcs_asymptotic :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ Real.log (N : ℝ) →
      ∃ A ⊆ Finset.Icc 1 N, ProgressionFree A ∧
        c * (N : ℝ) / (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) *
          Real.exp (-pairedExponent * Real.sqrt (Real.log (N : ℝ))) ≤ (A.card : ℝ) := by
  let β := -Real.log pairedArea
  have hβ : 0 < β := neg_pos.mpr (Real.log_neg pairedArea_pos pairedArea_lt_one)
  let γ : ℝ := 1 / Real.sqrt β + 1
  have hγ : 0 < γ := by dsimp [γ]; positivity
  let C : ℝ := 44000 * γ ^ 3
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨pairedArea / C, div_pos pairedArea_pos hC, ?_⟩
  intro N hLog
  have hn : 0 < N := by
    by_contra! hn
    have hz : N = 0 := by omega
    norm_num [hz] at hLog
  have hN : 0 < (N : ℝ) := by exact_mod_cast hn
  let L := Real.log (N : ℝ)
  have hL : 0 < L := by linarith
  let T := Real.sqrt L
  have hT : 0 < T := Real.sqrt_pos.2 hL
  have hT₁ : 1 ≤ T := by simpa [T] using Real.sqrt_le_sqrt hLog
  let U := Real.sqrt (L / β)
  have hU : 0 < U := Real.sqrt_pos.2 (div_pos hL hβ)
  let m := ⌈U⌉₊
  have hmL : U ≤ (m : ℝ) := Nat.le_ceil U
  have hmU : (m : ℝ) ≤ U + 1 := by
    have h := Nat.ceil_le_floor_add_one U
    have h' : (m : ℝ) ≤ (⌊U⌋₊ : ℝ) + 1 := by exact_mod_cast h
    linarith [Nat.floor_le hU.le]
  have hm : 0 < m := by exact_mod_cast hU.trans_le hmL
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  have hUrep : U = T / Real.sqrt β := Real.sqrt_div hL.le β
  have hU₂ : U ^ 2 = L / β := Real.sq_sqrt (div_nonneg hL.le hβ.le)
  have hbU : β * U = Real.sqrt β * T := by
    rw [hUrep, ← mul_div_assoc]
    apply (div_eq_iff (Real.sqrt_pos.2 hβ).ne').2
    have h := congrArg (fun z : ℝ => z * T) (Real.sq_sqrt hβ.le)
    nlinarith only [h]
  have hdiv : L / U = β * U := by
    apply (div_eq_iff hU.ne').2
    have he : β * U ^ 2 = L := by rw [hU₂]; field_simp
    nlinarith only [he]
  have hLoss : β * (m : ℝ) + L / (m : ℝ) ≤ 2 * Real.sqrt β * T + β := by
    have h₁ := mul_le_mul_of_nonneg_left hmU hβ.le
    have h₂ := div_le_div_of_nonneg_left hL.le hU hmL
    rw [hdiv, hbU] at h₂
    nlinarith only [h₁, h₂, hbU]
  have hDim : (m : ℝ) ≤ γ * T := by
    rw [hUrep] at hmU
    calc
      (m : ℝ) ≤ T / Real.sqrt β + 1 := hmU
      _ ≤ T / Real.sqrt β + T := by linarith only [hT₁]
      _ = γ * T := by dsimp [γ]; ring
  have hTpow : T ^ (3 : ℕ) = L ^ (3 / 2 : ℝ) := by
    dsimp [T]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hL.le]
    congr 1
    norm_num
  have hDimCube : (m : ℝ) ^ 3 ≤ γ ^ 3 * L ^ (3 / 2 : ℝ) := by
    have h := pow_le_pow_left₀ hmr.le hDim 3
    rwa [mul_pow, hTpow] at h
  obtain ⟨A, hA, hfree, hcount⟩ := pairedArcs_finite_bound hm hn
  let q : ℝ := (N : ℝ) ^ (1 / (m : ℝ))
  have hq : 0 < q := Real.rpow_pos_of_pos hN _
  have hExp : pairedArea * Real.exp (-pairedExponent * T) ≤ pairedArea ^ m / q := by
    have he : Real.exp (-β) = pairedArea := by dsimp [β]; rw [neg_neg, Real.exp_log pairedArea_pos]
    calc
      _ = Real.exp (-β - 2 * Real.sqrt β * T) := by
        rw [sub_eq_add_neg, Real.exp_add, he]
        change pairedArea * Real.exp (-(2 * Real.sqrt β) * T) =
          pairedArea * Real.exp (-(2 * Real.sqrt β * T))
        ring_nf
      _ ≤ Real.exp (-β * (m : ℝ) - L / (m : ℝ)) := by
        apply Real.exp_le_exp.mpr
        linarith
      _ = _ := by
        rw [Real.exp_sub, ← Real.rpow_natCast, Real.rpow_def_of_pos pairedArea_pos,
          show q = Real.exp (L * (1 / (m : ℝ))) from Real.rpow_def_of_pos hN _]
        dsimp only [β]
        ring_nf
  have hBalance : (N : ℝ) * (pairedArea ^ m / q) ≤
      (44000 * (m : ℝ) ^ 3) * (A.card : ℝ) := by
    rw [← mul_div_assoc]
    refine (div_le_iff₀ hq).2 ?_
    convert hcount using 1; ring
  have hfull : (N : ℝ) * (pairedArea * Real.exp (-pairedExponent * T)) ≤
      (C * L ^ (3 / 2 : ℝ)) * (A.card : ℝ) := calc
    _ ≤ (N : ℝ) * (pairedArea ^ m / q) := mul_le_mul_of_nonneg_left hExp hN.le
    _ ≤ (44000 * (m : ℝ) ^ 3) * (A.card : ℝ) := hBalance
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hDimCube (by norm_num : (0 : ℝ) ≤ 44000)
      simpa only [C, mul_assoc] using mul_le_mul_of_nonneg_right h (Nat.cast_nonneg A.card)
  refine ⟨A, hA, hfree, ?_⟩
  change pairedArea / C * (N : ℝ) / L ^ (3 / 2 : ℝ) * Real.exp (-pairedExponent * T) ≤ _
  have hp : 0 < L ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hL _
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < C * L ^ (3 / 2 : ℝ))).mp
  calc
    _ = (N : ℝ) * (pairedArea * Real.exp (-pairedExponent * T)) := by
      field_simp
    _ ≤ _ := by linarith [hfull]

#print axioms pairedExponent_lt_published
#print axioms pairedArcs_asymptotic

end

end PairedArcs
