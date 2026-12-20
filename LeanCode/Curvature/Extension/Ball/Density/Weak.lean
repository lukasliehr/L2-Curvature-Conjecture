import Curvature.Extension.Ball.Density.Lipschitz

/-!
# Weak derivatives across the inner sphere

Integration by parts for Lipschitz scalar functions, applied to all
scalar projections, avoids a choice of exceptional coordinate lines.
The sphere is null and the actual second derivative is taken off it.
-/

open Filter MeasureTheory Metric Set
open scoped NNReal ContDiff Topology Distributions RealInnerProductSpace

noncomputable section

namespace Curvature.Extension.Ball.Density

open Sobolev

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : Domain d → E} {c : Domain d} {R : ℝ}

theorem weak_of_lipschitz {K : ℝ≥0} (hf : LipschitzWith K f) (v : Domain d)
    {g : Domain d → E} (hd : ∀ᵐ x ∂volume, DifferentiableAt ℝ f x ∧ fderiv ℝ f x v = g x) :
    HasWeakDeriv volume ⊤ [v] f g := by
  have hm := memLp_top_of_bound
    (aestronglyMeasurable_lineDeriv (v := v) (𝕜 := ℝ) hf.continuous volume)
    (K * ‖v‖) (.of_forall fun _ => norm_lineDeriv_le_of_lipschitz ℝ hf)
  have he : (fun x => lineDeriv ℝ f x v) =ᵐ[volume] g := hd.mono fun _ h =>
    h.1.lineDeriv_eq_fderiv.trans h.2
  have hi : LocallyIntegrableOn f (⊤ : TopologicalSpace.Opens (Domain d)) :=
    hf.continuous.locallyIntegrable.locallyIntegrableOn _
  have hi' : LocallyIntegrableOn g (⊤ : TopologicalSpace.Opens (Domain d)) :=
    ((hm.ae_eq he).locallyIntegrable le_top).locallyIntegrableOn _
  refine ⟨hi, hi', fun φ => ?_⟩
  apply ext_inner_left ℝ
  intro w
  let L : E →L[ℝ] ℝ := innerSL ℝ w
  change L (∫ x, φ x • g x) = L _
  rw [← L.integral_comp_comm (integrable_test_smul hi' φ), map_smul,
    ← L.integral_comp_comm (integrable_test_smul hi (testD [v] φ))]
  obtain ⟨D, hD⟩ := φ.contDiff.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport (by simp)
  have h := (L.lipschitz.comp hf).integral_lineDeriv_mul_eq
    (μ := volume) hD φ.hasCompactSupport v
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hd] with x hx
    rw [map_smul, ((L.hasFDerivAt.comp x hx.1.hasFDerivAt).hasLineDerivAt v).lineDeriv,
      ContinuousLinearMap.comp_apply, hx.2, smul_eq_mul, mul_comm]
  · simp only [List.length_singleton, pow_one, neg_smul, one_smul, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
      map_neg, neg_mul, testD_cons, testD_nil, map_smul]
    rfl

namespace Cutoff

variable (χ : Cutoff d) (hR : 0 < R) (hf : SmoothAtBall f c R)

omit [CompleteSpace E] in
include hR hf in
theorem weak_gradient : HasWeakGradient ⊤ (χ.extend c R f) (D₁ (χ.extend c R f)) :=
  ⟨(χ.extend_C1 hR hf).continuous.locallyIntegrable.locallyIntegrableOn _,
    fun i => hasWeakDeriv_of_contDiffOn (χ.extend_C1 hR hf).contDiffOn (axis i)⟩

include hR hf in
theorem weak_hessian [NeZero d] (i j : Fin d) :
    HasWeakDeriv volume ⊤ [axis i, axis j] (χ.extend c R f)
      (fun x => D₂ (χ.extend c R f) x i j) := by
  let u := χ.extend c R f
  let L := ContinuousLinearMap.apply ℝ E (axis j)
  obtain ⟨K, hK⟩ := χ.fderiv_lipschitz hR hf
  have he : ∀ᵐ x ∂volume, ‖x - c‖ ≠ R := by
    rw [ae_iff]
    exact measure_mono_null (fun x hx => by
      simpa [mem_sphere, dist_eq_norm] using not_not.mp hx) (sphere_null c R)
  have hd : HasWeakDeriv volume ⊤ [axis i] (fun x => D₁ u x j)
      (fun x => D₂ u x i j) := by
    apply weak_of_lipschitz (L.lipschitz.comp hK) (axis i)
    filter_upwards [he] with x hx
    have hu : DifferentiableAt ℝ (fderiv ℝ u) x :=
      ((χ.smooth_off_sphere hR hf hx).fderiv_right
        (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).differentiableAt (by simp)
    have h := L.hasFDerivAt.comp x hu.hasFDerivAt
    refine ⟨h.differentiableAt, ?_⟩
    rw [h.fderiv]
    rfl
  exact (((χ.weak_gradient hR hf).2 j).append hd).perm (List.Perm.swap _ _ [])

end Cutoff
end Curvature.Extension.Ball.Density
