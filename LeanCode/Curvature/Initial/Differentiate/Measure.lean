import Curvature.Initial.Differentiate.Basic

/-!
# Frequency domination on spatial balls

Lemma 63.17 (`st:fd085-1:differentiate`). Work directly with an
almost everywhere cutoff. Multiplication by the frequency radius
preserves the cutoff and the square-integrability hypothesis.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped Real Manifold ContDiff Topology
noncomputable section

namespace Curvature.Initial.Differentiate
open Angular (Sphere Space)
open Sobolev (axis)

variable {p : Space × Sphere → ℝ} {b : Space × Sphere → ℂ}
    {h : Space → ℂ} {R : ℝ}

theorem cutoff_integrable (hh : MemLp h 2 volume)
    (hs : ∀ᵐ ξ ∂volume, R < ‖ξ‖ → h ξ = 0) : Integrable h volume := by
  let D := closedBall (0 : Space) R
  letI : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have hi : IntegrableOn h D volume := (hh.restrict D).integrable (by norm_num)
  refine (hi.integrable_indicator measurableSet_closedBall).congr ?_
  filter_upwards [hs] with ξ hξ
  by_cases hD : ξ ∈ D
  · exact indicator_of_mem hD _
  rw [indicator_of_notMem hD]
  exact (hξ (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hD))).symm

theorem radial_mem (hh : MemLp h 2 volume)
    (hs : ∀ᵐ ξ ∂volume, R < ‖ξ‖ → h ξ = 0) : MemLp (radial h) 2 volume := by
  have hm : Measurable (fun ξ : Space => (‖ξ‖ : ℂ)) :=
    Complex.measurable_ofReal.comp measurable_norm
  refine hh.of_le_mul (c := R) (hm.aestronglyMeasurable.mul hh.1) ?_
  filter_upwards [hs] with ξ hξ
  by_cases he : R < ‖ξ‖
  · simp [radial,hξ he]
  rw [radial,norm_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (le_of_not_gt he) (norm_nonneg _)

theorem radial_support (hs : ∀ᵐ ξ ∂volume, R < ‖ξ‖ → h ξ = 0) :
    ∀ᵐ ξ ∂volume, R < ‖ξ‖ → radial h ξ = 0 := by
  filter_upwards [hs] with ξ hξ he
  simp [radial,hξ he]

theorem integrand_measurable (hp : Measurable p) (hb : Measurable b)
    (hh : Measurable h) (x : Space) : Measurable (integrand p b h x) := by
  have hw : Measurable (fun ξ => (x,unit ξ)) := measurable_const.prodMk unit_measurable
  have h₁ : Measurable (fun ξ : Space => (‖ξ‖ : ℂ)) := Complex.measurable_ofReal.comp measurable_norm
  have h₂ := Complex.measurable_ofReal.comp (hp.comp hw)
  exact Measurable.ite (measurableSet_singleton (0:Space)) measurable_const
    ((((measurable_const.mul h₁).mul h₂).cexp.mul (hb.comp hw)).mul hh)

theorem majorant (p : Space × Sphere → ℝ) (hb : Continuous b) (hh : MemLp h 2 volume)
    (hs : ∀ᵐ ξ ∂volume, R < ‖ξ‖ → h ξ = 0) (x : Space) :
    ∃ g : Space → ℝ, Integrable g volume ∧
      ∀ ξ, ∀ z ∈ ball x 1, ‖integrand p b h z ξ‖ ≤ g ξ := by
  have hc : IsCompact (closedBall x 1 ×ˢ (univ : Set Sphere)) :=
    (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hb.continuousOn
  refine ⟨_,(cutoff_integrable hh hs).norm.const_mul (max 0 B),fun ξ z hz => ?_⟩
  by_cases he : ξ = 0
  · rw [integrand,if_pos he,norm_zero]
    exact mul_nonneg (le_max_left _ _) (norm_nonneg _)
  rw [integrand,if_neg he,norm_mul,norm_mul,mul_assoc Complex.I,← Complex.ofReal_mul,
    Complex.norm_exp_I_mul_ofReal,one_mul]
  exact mul_le_mul_of_nonneg_right ((hB (z,unit ξ) ⟨ball_subset_closedBall hz,trivial⟩).trans
    (le_max_right _ _)) (norm_nonneg _)

theorem integrable (hp : Measurable p) (hb : Continuous b) (hh : MemLp h 2 volume)
    (hs : ∀ᵐ ξ ∂volume, R < ‖ξ‖ → h ξ = 0) (x : Space) : Integrable (integrand p b h x) volume := by
  obtain ⟨g,hg,hb'⟩ := majorant p hb hh hs x
  have hm := integrand_measurable hp hb.measurable hh.1.stronglyMeasurable_mk.measurable x
  exact hg.mono' (hm.aestronglyMeasurable.congr (integrand_congr p b hh.1.ae_eq_mk.symm x))
    (.of_forall fun ξ => hb' ξ x (mem_ball_self zero_lt_one))

end Curvature.Initial.Differentiate
