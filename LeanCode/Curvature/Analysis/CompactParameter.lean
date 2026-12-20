import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Calculus on compact parameter sets and matrix inversion

Lemma 18.2, `st:fm020-1:calculus-bridges` (part04.tex, lines 250–299).
The tube lemma gives a uniform estimate on the compact set as the time
variable approaches a point within the interval. A mean value bound for
the linearization error then applies on a convex relative neighbourhood.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Curvature

section Parameter

variable {Y E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E]
  {I : Set ℝ} {K : Set Y} {f g : ℝ → Y → E}

private theorem uniform_section_bound (hK : IsCompact K)
    (hf : ContinuousOn (Function.uncurry f) (I ×ˢ K)) {t : ℝ} (ht : t ∈ I)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ I, dist s t < δ → ∀ y ∈ K, ‖f s y - f t y‖ < ε := by
  let D : ℝ × Y → ℝ := fun p => ‖f p.1 p.2 - f t p.2‖
  have hc : ContinuousOn D (I ×ˢ K) := by
    have hc' : ContinuousOn (fun p : ℝ × Y => f t p.2) (I ×ˢ K) :=
      hf.comp (f := fun p : ℝ × Y => (t, p.2)) (continuous_const.prodMk continuous_snd).continuousOn
        (fun _ hp => ⟨ht, hp.2⟩)
    exact (hf.sub hc').norm
  have hz : Iio ε ∈ 𝓝ˢ ({0} : Set ℝ) := by
    rw [nhdsSet_singleton]
    exact Iio_mem_nhds hε
  have htube : D ⁻¹' Iio ε ∈ 𝓝ˢ[I ×ˢ K] ({t} ×ˢ K) := by
    refine nhdsSetWithin_mono_left ?_ (hc.preimage_mem_nhdsSetWithin_of_mem_nhdsSet hz)
    rintro ⟨s, y⟩ ⟨(rfl : s = t), hy⟩
    exact ⟨⟨ht, hy⟩, by simp [D]⟩
  obtain ⟨u, hu, hsub⟩ := generalized_tube_lemma_left isCompact_singleton hK htube
  rw [nhdsSetWithin_singleton] at hu
  obtain ⟨δ, hδ, hδu⟩ := Metric.mem_nhdsWithin_iff.mp hu
  exact ⟨δ, hδ, fun s hs hst y hy => hsub (a := (s, y)) ⟨hδu ⟨hst, hs⟩, hy⟩⟩

variable [MeasurableSpace Y] [OpensMeasurableSpace Y] [T2Space Y]
  {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]

/-- Joint continuity gives integrability on each compact section. -/
theorem integrableOn_compact_section (hK : IsCompact K)
    (hf : ContinuousOn (Function.uncurry f) (I ×ˢ K)) {t : ℝ} (ht : t ∈ I) :
    IntegrableOn (f t) K μ :=
  ContinuousOn.integrableOn_compact hK
    (hf.comp (f := fun y => (t, y)) (continuous_const.prodMk continuous_id).continuousOn
      fun _ hy => ⟨ht, hy⟩)

variable [NormedSpace ℝ E]

/-- Continuity of the integral over the fixed compact set. -/
theorem continuousOn_setIntegral_compact (hK : IsCompact K)
    (hf : ContinuousOn (Function.uncurry f) (I ×ˢ K)) :
    ContinuousOn (fun t => ∫ y in K, f t y ∂μ) I := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨c, hc, hsmall⟩ : ∃ c : ℝ, 0 < c ∧ c * μ.real K < ε := by
    simpa only [mul_comm] using exists_pos_mul_lt hε (μ.real K)
  obtain ⟨δ, hδ, h⟩ := uniform_section_bound hK hf ht hc
  refine ⟨δ, hδ, fun s hs hst => ?_⟩
  rw [dist_eq_norm, ← integral_sub (integrableOn_compact_section hK hf hs)
    (integrableOn_compact_section hK hf ht)]
  exact (norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
    (fun y hy => (h s hs hst y hy).le)).trans_lt hsmall

/-- Differentiate the compact-set integral within the time interval.
Only a one-sided neighbourhood is used at an included endpoint. -/
theorem hasDerivWithinAt_setIntegral_compact (hI : Convex ℝ I) (hK : IsCompact K)
    (hf : ContinuousOn (Function.uncurry f) (I ×ˢ K))
    (hg : ContinuousOn (Function.uncurry g) (I ×ˢ K))
    (hd : ∀ t ∈ I, ∀ y ∈ K, HasDerivWithinAt (fun s => f s y) (g t y) I t)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s => ∫ y in K, f s y ∂μ) (∫ y in K, g t y ∂μ) I t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨c, hc, hsmall⟩ : ∃ c : ℝ, 0 < c ∧ c * μ.real K < ε := by
    simpa only [mul_comm] using exists_pos_mul_lt hε (μ.real K)
  obtain ⟨δ, hδ, h⟩ := uniform_section_bound hK hg ht hc
  let J := Metric.ball t δ ∩ I
  have hJ : Convex ℝ J := (convex_ball _ _).inter hI
  have htJ : t ∈ J := ⟨Metric.mem_ball_self hδ, ht⟩
  have hn : J ∈ 𝓝[I] t := Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, Subset.rfl⟩
  filter_upwards [hn] with s hs
  have hbound (y : Y) (hy : y ∈ K) :
      ‖f s y - f t y - (s - t) • g t y‖ ≤ c * ‖s - t‖ := by
    have hdiff (u : ℝ) (hu : u ∈ J) :
        HasDerivWithinAt (fun v => f v y - (v - t) • g t y) (g u y - g t y) J u := by
      have hl := ((hasDerivAt_id u).sub_const t).smul_const (g t y)
      rw [one_smul] at hl
      exact ((hd u hu.2 y hy).mono inter_subset_right).sub hl.hasDerivWithinAt
    have he := hJ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun u => g u y - g t y) hdiff (fun u hu => (h u hu.2 hu.1 y hy).le) htJ hs
    simpa only [sub_self, zero_smul, sub_zero, sub_right_comm (f s y) _ (f t y)] using he
  have hs' : Integrable (f s) (μ.restrict K) := integrableOn_compact_section hK hf hs.2
  have ht' : Integrable (f t) (μ.restrict K) := integrableOn_compact_section hK hf ht
  have hg' : Integrable (fun y => (s - t) • g t y) (μ.restrict K) :=
    (integrableOn_compact_section hK hg ht).smul _
  have hsub : Integrable (fun y => f s y - f t y) (μ.restrict K) := hs'.sub ht'
  rw [← integral_sub hs' ht', ← integral_smul, ← integral_sub hsub hg']
  refine (norm_setIntegral_le_of_norm_le_const hK.measure_lt_top hbound).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg _)

/-- Part (1) of `st:fm020-1:calculus-bridges`. For a nontrivial interval
the within derivative is unique and the integral is continuously differentiable. -/
theorem contDiffOn_setIntegral_compact (hI : Convex ℝ I) (hnt : I.Nontrivial)
    (hK : IsCompact K) (hf : ContinuousOn (Function.uncurry f) (I ×ˢ K))
    (hg : ContinuousOn (Function.uncurry g) (I ×ˢ K))
    (hd : ∀ t ∈ I, ∀ y ∈ K, HasDerivWithinAt (fun s => f s y) (g t y) I t) :
    ContDiffOn ℝ 1 (fun s => ∫ y in K, f s y ∂μ) I ∧
    ∀ t ∈ I, derivWithin (fun s => ∫ y in K, f s y ∂μ) I t = ∫ y in K, g t y ∂μ := by
  have hu := uniqueDiffOn_convex hI (hI.nontrivial_iff_nonempty_interior.mp hnt)
  have h (t : ℝ) (ht : t ∈ I) :=
    hasDerivWithinAt_setIntegral_compact (μ := μ) hI hK hf hg hd ht
  have heq := fun t ht => (h t ht).derivWithin (hu t ht)
  refine ⟨(contDiffOn_one_iff_derivWithin hu).mpr ⟨fun t ht => (h t ht).differentiableWithinAt, ?_⟩,
    heq⟩
  exact (continuousOn_setIntegral_compact (μ := μ) hK hg).congr heq

end Parameter

open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Part (4) of `st:fm020-1:calculus-bridges`. For the matrix operator
norm this follows directly from inversion in a complete normed algebra. -/
theorem contDiffAt_matrix_inv {A : Matrix n n ℝ} (h : A.det ≠ 0) :
    ContDiffAt ℝ ∞ (fun B : Matrix n n ℝ => B⁻¹) A := by
  have ha := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h)
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact contDiffAt_ringInverse ℝ ha.unit

theorem contDiffOn_matrix_inv :
    ContDiffOn ℝ ∞ (fun B : Matrix n n ℝ => B⁻¹) {A | A.det ≠ 0} :=
  fun _ h => (contDiffAt_matrix_inv h).contDiffWithinAt

end Curvature
