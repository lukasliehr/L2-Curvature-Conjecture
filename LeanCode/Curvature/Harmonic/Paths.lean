import Curvature.Geometry.Distance

/-!
# Subintervals and components of the length distance

`st:harmonic-a:conventions`. Restrict the Lebesgue integral of the speed
to the subinterval. Under an affine change the factor from the tangent
map cancels exactly, including for a subinterval containing cuts.
-/

open Filter MeasureTheory Metric Set Manifold Bundle
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.IsRiemannian

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {g : BilinearField 𝓘(ℝ, E) M} (hg : IsRiemannian 𝓘(ℝ, E) g)
    {x y : M} {a b d : ℝ}

local notation "I" => 𝓘(ℝ, E)

def sublength (P : Admissible E x y) (a b : ℝ) : ℝ := ∫ t in Icc a b, hg.cutSpeed P t

@[simp] theorem sublength_same (P : Admissible E x y) (a : ℝ) : hg.sublength P a a = 0 := by
  simp [sublength]

theorem sublength_speed (P : Admissible E x y) (a b : ℝ) :
    hg.sublength P a b = ∫ t in Icc a b, hg.speed P.curve t :=
  integral_congr_ae (ae_restrict_of_ae (hg.cutSpeed_ae P))

theorem speed_affine (γ : ℝ → M) (a : ℝ) (hd : 0 < d) (t : ℝ) :
    hg.speed (γ ∘ (fun u => a + d * u)) t = d * hg.speed γ (a + d * t) := by
  let L : ℝ → ℝ := fun u => a + d * u
  have hl : HasDerivAt L d t := by
    have hh := ((hasDerivAt_id t).const_mul d).const_add a
    rw [mul_one] at hh
    exact hh
  letI : RiemannianBundle (fun p : M => TangentSpace I p) := hg.tangentMetric
  by_cases h : MDifferentiableAt 𝓘(ℝ) I γ (L t)
  · change ‖mfderiv 𝓘(ℝ) I (γ ∘ L) t 1‖ = d * ‖mfderiv 𝓘(ℝ) I γ (L t) 1‖
    erw [mfderiv_comp _ h hl.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      ContinuousLinearMap.comp_apply, hl.hasFDerivAt.fderiv]
    have he : ContinuousLinearMap.toSpanSingleton ℝ d (1:ℝ) = d • (1:ℝ) := by simp
    erw [he, map_smul]
    have heq (z : M) (v : TangentSpace I z) : ‖d • v‖ = d * ‖v‖ := by
      rw [hg.tangent_norm, hg.tangent_norm, map_smul, map_smul, smul_apply,
        smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd.le]
    exact heq _ _
  · have hn : ¬MDifferentiableAt 𝓘(ℝ) I (γ ∘ L) t := by
      intro hh
      let F : ℝ → ℝ := fun x => (x - a) / d
      have hf : DifferentiableAt ℝ F (L t) := by unfold F; fun_prop
      have h₁ : F (L t) = t := by unfold F L; field_simp; ring
      have h₂ : (γ ∘ L) ∘ F = γ := by
        funext x
        simp only [Function.comp_apply, F, L]
        rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
      have he := (show MDifferentiableAt 𝓘(ℝ) I (γ ∘ L) (F (L t)) by rwa [h₁]).comp (L t)
        hf.mdifferentiableAt
      exact h (h₂ ▸ he)
    change ‖mfderiv 𝓘(ℝ) I (γ ∘ L) t 1‖ = d * ‖mfderiv 𝓘(ℝ) I γ (L t) 1‖
    rw [mfderiv_zero_of_not_mdifferentiableAt hn, mfderiv_zero_of_not_mdifferentiableAt h]
    simp
    exact norm_zero

theorem sublength_affine (P : Admissible E x y) (hab : a < b) :
    (∫ t in Icc (0:ℝ) 1, hg.speed (P.curve ∘ (fun u => a + (b-a)*u)) t) =
      hg.sublength P a b := by
  have hp := sub_pos.mpr hab
  rw [hg.sublength_speed, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le hab.le]
  simp_rw [hg.speed_affine P.curve a hp]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => hg.speed P.curve (a+x)) hp.ne',
    intervalIntegral.integral_comp_add_left, mul_zero, mul_one, add_zero, add_sub_cancel,
    smul_eq_mul, mul_inv_cancel_left₀ hp.ne']

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem Admissible.component (P : Admissible E x y) (t : ℝ) (ht : t ∈ Icc 0 1) :
    P.curve t ∈ connectedComponent x :=
  (isPreconnected_Icc.image P.curve P.continuous).subset_connectedComponent
    ⟨0,left_mem_Icc.mpr zero_le_one,P.start⟩ ⟨t,ht,rfl⟩

end Curvature.IsRiemannian
