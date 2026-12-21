import Curvature.Initial.Inversion.Metric.Basic
import Curvature.Initial.Inversion.Annulus.Basic
import Curvature.Initial.Differentiate.Basic

/-!
# Pointwise phase integrals with a locally bounded Borel amplitude

Definition `st:initial-inversion:setting` (2). The specified
representative is zero off an annulus. Every other representative
of the same L² class gives the same absolutely convergent integral
at each spatial point.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.Inversion
open Angular (Sphere)
open Differentiate (integrand unit unit_measurable normalization)

structure Admissible (b : Amplitude) : Prop where
  measurable : Measurable b
  bound : ∀ L : ℝ, 0 < L → ∃ B : ℝ, 0 ≤ B ∧ ∀ x : X, ‖x‖ ≤ L →
    ∀ w : Sphere, ‖b (x,w)‖ ≤ B

variable {b : Amplitude} {v : Seed}

theorem admissible_of_continuous (hb : Continuous b) : Admissible b := by
  refine ⟨hb.measurable,fun L _ => ?_⟩
  have hc : IsCompact (Metric.closedBall (0:X) L ×ˢ (univ : Set Sphere)) :=
    (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hb.continuousOn
  exact ⟨max 0 B,le_max_left _ _,fun x hx w =>
    (hB (x,w) ⟨mem_closedBall_zero_iff.mpr hx,trivial⟩).trans (le_max_right _ _)⟩

theorem Admissible.point (hb : Admissible b) (x : X) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : Sphere, ‖b (x,w)‖ ≤ B := by
  obtain ⟨B,hB,he⟩ := hb.bound (‖x‖+1) (by positivity)
  exact ⟨B,hB,he x (le_add_of_nonneg_right zero_le_one)⟩

theorem joint_measurable (hv : Measurable v) (hb : Admissible b)
    {f : X → ℂ} (hf : Measurable f) :
    Measurable (fun z : X × X => integrand v b f z.1 z.2) := by
  have hw : Measurable (fun z : X × X => (z.1,unit z.2)) :=
    measurable_fst.prodMk (unit_measurable.comp measurable_snd)
  have h₁ : Measurable (fun z : X × X => (‖z.2‖ : ℂ)) :=
    Complex.measurable_ofReal.comp measurable_snd.norm
  have h₂ := Complex.measurable_ofReal.comp (hv.comp hw)
  exact Measurable.ite ((measurableSet_singleton (0:X)).preimage measurable_snd) measurable_const
    ((((measurable_const.mul h₁).mul h₂).cexp.mul (hb.measurable.comp hw)).mul
      (hf.comp measurable_snd))

theorem section_measurable (hv : Measurable v) (hb : Admissible b)
    {f : X → ℂ} (hf : Measurable f) (x : X) : Measurable (integrand v b f x) := by
  exact (joint_measurable hv hb hf).comp (measurable_const.prodMk measurable_id)

theorem section_bound (hb : Admissible b) (x : X) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : X → ℂ) (ξ : X), ‖integrand v b f x ξ‖ ≤ B * ‖f ξ‖ := by
  obtain ⟨B,hB,he⟩ := hb.point x
  refine ⟨B,hB,fun f ξ => ?_⟩
  by_cases h : ξ = 0
  · rw [integrand,if_pos h,norm_zero]
    exact mul_nonneg hB (norm_nonneg _)
  rw [integrand,if_neg h,norm_mul,norm_mul,mul_assoc Complex.I,← Complex.ofReal_mul,
    Complex.norm_exp_I_mul_ofReal,one_mul]
  exact mul_le_mul_of_nonneg_right (he _) (norm_nonneg _)

theorem section_integrable (hv : Measurable v) (hb : Admissible b) (h : Dstar) (x : X) :
    Integrable (integrand v b h.val x) volume := by
  obtain ⟨B,_,he⟩ := section_bound (v := v) hb x
  have hm := section_measurable hv hb (Lp.stronglyMeasurable h.val).measurable x
  exact ((integrable h).norm.const_mul B).mono' hm.aestronglyMeasurable
    (.of_forall fun ξ => he h.val ξ)

theorem representative_independent (hv : Measurable v) (hb : Admissible b) (h : Dstar)
    {f : X → ℂ} (hf : f =ᵐ[volume] h.val) :
    (∀ x, Integrable (integrand v b f x) volume) ∧
      Differentiate.T v b f = Differentiate.T v b (rep h) :=
  ⟨fun x => (section_integrable hv hb h x).congr (Differentiate.integrand_congr _ _ hf.symm _),
    Differentiate.congr _ _ (hf.trans (rep_ae h).symm)⟩

def operator (hv : Measurable v) (hb : Admissible b) : Dstar →ₗ[ℂ] (X → ℂ) where
  toFun h := Differentiate.T v b h.val
  map_add' h k := by
    funext x
    change normalization • (∫ ξ, integrand v b (h+k).val x ξ) =
      normalization • (∫ ξ, integrand v b h.val x ξ) + normalization • (∫ ξ, integrand v b k.val x ξ)
    rw [← smul_add,← integral_add (section_integrable hv hb _ _) (section_integrable hv hb _ _)]
    apply congrArg (normalization • ·)
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add h.val k.val] with ξ he
    change (h+k).val ξ = _ at he
    by_cases hξ : ξ = 0 <;> simp only [integrand,hξ,he,Pi.add_apply,if_true,if_false,mul_add,add_zero]
  map_smul' c h := by
    funext x
    change normalization • (∫ ξ, integrand v b (c • h).val x ξ) =
      c • normalization • (∫ ξ, integrand v b h.val x ξ)
    rw [smul_comm c normalization,← integral_smul c]
    apply congrArg (normalization • ·)
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c h.val] with ξ he
    change (c • h).val ξ = _ at he
    by_cases hξ : ξ = 0
    · simp [integrand,hξ]
    simp only [integrand,if_neg hξ,he,Pi.smul_apply,smul_eq_mul]
    ring

end Curvature.Initial.Inversion
