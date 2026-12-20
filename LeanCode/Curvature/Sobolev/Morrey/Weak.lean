import Curvature.Sobolev.Morrey.Smooth
import Curvature.Measure.Mollifier.H1
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Morrey representatives for weak gradients

Mollification directly approximates the whole-space field and its weak
gradient. The smooth estimates require no compact support. The pointwise
limits are identified by an almost everywhere convergent subsequence.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Real Topology ContDiff

namespace Curvature.Sobolev.Morrey

variable {d : ℕ} {p : ℝ} {E : Type*} [NormedAddCommGroup E]
    {u : Domain d → E} {F : ℕ → Domain d → E}

private theorem cauchy {q : ℝ≥0∞} (hq : 1 ≤ q) (hu : MemLp u q)
    (hF : ∀ n, Continuous (F n)) (ht : Tendsto (fun n ↦ eLpNorm (F n - u) q volume) atTop (𝓝 0)) :
    Tendsto (fun z : ℕ × ℕ ↦ eLpNorm (F z.1 - F z.2) q volume) atTop (𝓝 0) := by
  have ha : Tendsto (fun z : ℕ × ℕ ↦ z.1) atTop atTop :=
    by rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have hb : Tendsto (fun z : ℕ × ℕ ↦ z.2) atTop atTop :=
    by rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have he := (ht.comp ha).add (ht.comp hb)
  rw [zero_add] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ ↦ zero_le) fun z ↦ ?_
  have h := eLpNorm_sub_le ((hF z.1).aestronglyMeasurable.sub hu.1)
    ((hF z.2).aestronglyMeasurable.sub hu.1) hq
  rw [sub_sub_sub_cancel_right] at h
  exact h

private theorem norm_upper {q : ℝ≥0∞} (hq : 1 ≤ q) (hu : MemLp u q)
    {v : Domain d → E} (hv : Continuous v) :
    eLpNorm v q volume ≤ eLpNorm (v-u) q volume + eLpNorm u q volume := by
  have he := eLpNorm_add_le (hv.aestronglyMeasurable.sub hu.1) hu.1 hq
  rwa [sub_add_cancel] at he

variable [NormedSpace ℝ E] {g : Domain d → Gradient d E}

private theorem gradient_sub {v w : Domain d → E} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    classicalGradient (v - w) = classicalGradient v - classicalGradient w := by
  funext x
  ext j
  simp [classicalGradient, fderiv_sub (hv.differentiable (by simp) x)
    (hw.differentiable (by simp) x)]

variable [NeZero d]

theorem p_ge_one (hp : (d : ℝ) < p) : 1 ≤ ENNReal.ofReal p := by
  simpa using ENNReal.ofReal_le_ofReal (gt_one hp).le

theorem pointwise_cauchy (hp : (d : ℝ) < p) (hu : MemLp u (ENNReal.ofReal p))
    (hg : MemLp g (ENNReal.ofReal p)) (hc : ∀ n, ContDiff ℝ ∞ (F n))
    (hf : Tendsto (fun n ↦ eLpNorm (F n-u) (ENNReal.ofReal p) volume) atTop (𝓝 0))
    (hG : Tendsto (fun n ↦ eLpNorm (classicalGradient (F n)-g) (ENNReal.ofReal p) volume)
      atTop (𝓝 0)) (x : Domain d) : CauchySeq (fun n ↦ F n x) := by
  have h₁ := cauchy (p_ge_one hp) hu (fun n ↦ (hc n).continuous) hf
  have hd (n) : ContDiff ℝ 1 (F n) := (hc n).of_le (by simp)
  have h₂ := cauchy (p_ge_one hp) hg (fun n ↦ classicalGradient_continuous (hd n)) hG
  have h := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (unitVolume d ^ (-1 / p)))
    h₁ (Or.inr ENNReal.ofReal_ne_top)).add
    (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (constant d p))
      h₂ (Or.inr ENNReal.ofReal_ne_top))
  simp only [mul_zero, zero_add] at h
  have he : Tendsto (fun q : ℕ × ℕ ↦ ‖F q.1 x - F q.2 x‖ₑ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ ↦ zero_le) fun q ↦ ?_
    have hb := smooth_sup (u := F q.1 - F q.2) ((hd q.1).sub (hd q.2)) hp x
    rw [gradient_sub (hc _) (hc _)] at hb
    exact hb
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  simpa only [Function.comp_def, toReal_enorm, ENNReal.toReal_zero, dist_eq_norm] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he

/-- The two inequalities in pointwise form. -/
def Bounds (s : Set (Domain d)) (p : ℝ) (v : Domain d → E) (A B : ℝ≥0∞) : Prop :=
  (∀ x ∈ s, ‖v x‖ₑ ≤ ENNReal.ofReal (unitVolume d ^ (-1 / p)) * A +
    ENNReal.ofReal (constant d p) * B) ∧
  ∀ x ∈ s, ∀ y ∈ s, ‖v x - v y‖ₑ ≤
    ENNReal.ofReal (holderConstant d p * ‖x-y‖ ^ exponent d p) * B

omit [NormedSpace ℝ E] in
theorem Bounds.continuous {v : Domain d → E} {A B : ℝ≥0∞} (h : Bounds univ p v A B)
    (hp : (d : ℝ) < p) (hb : B ≠ ⊤) : Continuous v := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have he : Continuous fun y ↦
      ENNReal.ofReal (holderConstant d p * ‖y-x‖ ^ exponent d p) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul
      ((continuous_id.sub continuous_const).norm.rpow_const (fun _ ↦ Or.inr (exponent_pos hp).le)))
  have ht := ENNReal.Tendsto.mul_const (b := B) (he.tendsto x) (Or.inr hb)
  simp only [sub_self, norm_zero, Real.zero_rpow (exponent_pos hp).ne', mul_zero,
    ENNReal.ofReal_zero, zero_mul] at ht
  rw [ContinuousAt, tendsto_iff_enorm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ zero_le) fun _ ↦ h.2 _ (mem_univ _) _ (mem_univ _)

variable [CompleteSpace E]

theorem of_approximation (hp : (d : ℝ) < p) (hu : MemLp u (ENNReal.ofReal p))
    (hg : MemLp g (ENNReal.ofReal p)) (hc : ∀ n, ContDiff ℝ ∞ (F n))
    (hf : Tendsto (fun n ↦ eLpNorm (F n-u) (ENNReal.ofReal p) volume) atTop (𝓝 0))
    (hG : Tendsto (fun n ↦ eLpNorm (classicalGradient (F n)-g) (ENNReal.ofReal p) volume)
      atTop (𝓝 0)) :
    ∃ v, Continuous v ∧ v =ᵐ[volume] u ∧ Bounds univ p v
      (eLpNorm u (ENNReal.ofReal p) volume) (eLpNorm g (ENNReal.ofReal p) volume) := by
  choose v hv using fun x ↦ cauchySeq_tendsto_of_complete (pointwise_cauchy hp hu hg hc hf hG x)
  have he : v =ᵐ[volume] u := by
    obtain ⟨k,hk,hk'⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
      (ne_of_gt (zero_lt_one.trans_le (p_ge_one hp)))
      (fun n ↦ (hc n).continuous.aestronglyMeasurable) hu.1 hf).exists_seq_tendsto_ae
    exact hk'.mono fun x hx ↦ tendsto_nhds_unique ((hv x).comp hk.tendsto_atTop) hx
  have ha := hf.add (tendsto_const_nhds (x := eLpNorm u (ENNReal.ofReal p) volume))
  have hb := hG.add (tendsto_const_nhds (x := eLpNorm g (ENNReal.ofReal p) volume))
  rw [zero_add] at ha hb
  have hd (n) : ContDiff ℝ 1 (F n) := (hc n).of_le (by simp)
  have h₁ (n) := norm_upper (p_ge_one hp) hu (hc n).continuous
  have h₂ (n) := norm_upper (p_ge_one hp) hg (classicalGradient_continuous (hd n))
  have hh : Bounds univ p v (eLpNorm u (ENNReal.ofReal p) volume)
      (eLpNorm g (ENNReal.ofReal p) volume) := by
    constructor
    · intro x _
      refine le_of_tendsto_of_tendsto' (hv x).enorm
        ((ENNReal.Tendsto.const_mul ha (Or.inr ENNReal.ofReal_ne_top)).add
        (ENNReal.Tendsto.const_mul hb (Or.inr ENNReal.ofReal_ne_top))) fun n ↦ ?_
      exact (smooth_sup (hd n) hp x).trans
        (add_le_add (mul_le_mul_right (h₁ n) _) (mul_le_mul_right (h₂ n) _))
    · intro x _ y _
      by_cases hxy : x = y
      · simp [hxy]
      refine le_of_tendsto_of_tendsto' ((hv x).sub (hv y)).enorm
        (ENNReal.Tendsto.const_mul hb (Or.inr ENNReal.ofReal_ne_top)) fun n ↦ ?_
      exact (smooth_holder (hd n) hp x y hxy).trans (mul_le_mul_right (h₂ n) _)
  exact ⟨v,hh.continuous hp hg.2.ne,he,hh⟩

/-- The two whole-space bounds on the unique continuous representative. -/
theorem whole (hp : (d : ℝ) < p) (hu : MemLp u (ENNReal.ofReal p))
    (hg : MemLp g (ENNReal.ofReal p)) (hw : HasWeakGradient ⊤ u g) :
    ∃ v, Continuous v ∧ v =ᵐ[volume] u ∧ Bounds univ p v
      (eLpNorm u (ENNReal.ofReal p) volume) (eLpNorm g (ENNReal.ofReal p) volume) ∧
      ∀ w, Continuous w → w =ᵐ[volume] u → w = v := by
  obtain ⟨ρ,_,_⟩ := exists_unit_mollifier (V := Domain d)
  let r := fun n : ℕ ↦ 1 / ((n:ℝ) + 1)
  have hr (n) : 0 < r n := by unfold r; positivity
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F := fun n ↦ ρ.convolve (hr n) u
  have hc (n) : ContDiff ℝ ∞ (F n) :=
    ρ.contDiff_convolve (hr n) (hu.locallyIntegrable (p_ge_one hp))
  have hf := ρ.tendsto_convolve (p_ge_one hp) ENNReal.ofReal_lt_top hu hr ht
  have hG := ρ.tendsto_convolve (p_ge_one hp) ENNReal.ofReal_lt_top hg hr ht
  have he (n) : classicalGradient (F n) = ρ.convolve (hr n) g :=
    ρ.gradient_convolve (hr n) hw (hg.locallyIntegrable (p_ge_one hp))
  obtain ⟨v,hv,heq,hb⟩ := of_approximation hp hu hg hc hf (by simp_rw [he]; exact hG)
  exact ⟨v,hv,heq,hb,fun w h₁ h₂ ↦ (h₁.ae_eq_iff_eq volume hv).mp (h₂.trans heq.symm)⟩

end Curvature.Sobolev.Morrey
