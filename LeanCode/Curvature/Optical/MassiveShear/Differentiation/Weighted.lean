import Curvature.Optical.MassiveShear.Differentiation.Core
import Curvature.Optical.MassiveShear.Differentiation.Decays
import Curvature.Optical.MassiveShear.Differentiation.Model
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Weighted solutions in the optical chart

For `st:a19-massive-shear:differentiation`. Conjugation by the weight `r(εy)` changes the zero order
coefficient by `O(ε)`. The solution with a right side of size `r^{-5/2}` therefore has every
derivative in the level, the plane variable and the angle in `L²` with one power of `r`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
noncomputable section

namespace Curvature.Optical.MassiveShear.Differentiation

open Sharp (X)
open Sobolev (L2Class axis)

section General

variable {J Q F W : Type} [TopologicalSpace J] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The translates of a function with bounded derivatives. -/
theorem Tame.planar {c : X → F} (hc : ContDiff ℝ ∞ c)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ n c y‖ ≤ C) (O : Set (Q × X)) :
    Tame O fun (p : Q × X) (z : J × X) => c (z.2 + p.2) := by
  let L : Q × X →L[ℝ] X := .snd ℝ Q X
  have he (n : ℕ) (p : Q × X) (z : J × X) : iteratedFDeriv ℝ n (fun p : Q × X => c (z.2 + p.2)) p =
      (iteratedFDeriv ℝ n c (z.2 + p.2)).compContinuousLinearMap fun _ => L := by
    have h₁ := L.iteratedFDeriv_comp_right (f := fun y => c (z.2 + y))
      (hc.comp (contDiff_const.add contDiff_id)) p (i := n) (by exact_mod_cast le_top)
    rw [iteratedFDeriv_comp_add_left] at h₁
    exact h₁
  refine ⟨fun z => (hc.comp (contDiff_const.add contDiff_snd)).contDiffOn,fun n p _ => ?_,
    fun n p _ => ?_⟩
  · simp only [he]
    have h₁ : Continuous fun z : J × X => iteratedFDeriv ℝ n c (z.2 + p.2) :=
      (hc.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp (by fun_prop)
    exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => L)).continuous.comp h₁
  · obtain ⟨C,hC⟩ := hb n
    refine ⟨C * ∏ _i : Fin n, ‖L‖,.of_forall fun q z => ?_⟩
    rw [he]
    exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      (mul_le_mul_of_nonneg_right (hC _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

variable [CompactSpace J] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Classical functions with all derivatives square integrable against the weight. -/
def Weighted (O : Set Q) (u : Q × X → C(J,W)) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ (V : Q × X → C(J,L2Class 2 W)) (F : Q × X → C(J,W)),
    Represents O V F ∧ ∀ q ∈ O, ∀ y, u (q,y) = (wide ε y)⁻¹ • F (q,y)

namespace Weighted

variable {O : Set Q} {u : Q × X → C(J,W)}

theorem smooth (h : Weighted O u) : ContDiffOn ℝ ∞ u (O ×ˢ univ) := by
  obtain ⟨ε,-,-,V,F,hF,he⟩ := h
  have h₁ : ContDiff ℝ ∞ fun p : Q × X => (wide ε p.2)⁻¹ :=
    ((wide_smooth ε).comp contDiff_snd).inv fun p => (wide_pos ε p.2).ne'
  exact (h₁.contDiffOn.smul hF.smooth).congr fun p hp => he p.1 hp.1 p.2

/-- The weighted square integral and the supremum are finite, uniformly on the paths. -/
theorem bounds (h : Weighted O u) {q : Q} (hq : q ∈ O) : ∃ C : ℝ, ∀ t : J,
    MemLp (fun y => weight y • u (q,y) t) 2 volume ∧
    eLpNorm (fun y => weight y • u (q,y) t) 2 volume ≤ ENNReal.ofReal C ∧
    ∀ y, weight y * ‖u (q,y) t‖ ≤ C := by
  obtain ⟨ε,h₀,h₁,V,F,hF,he⟩ := h
  obtain ⟨C,hC⟩ := hF.bounded q hq
  have hle (t : J) (y : X) : ‖weight y • u (q,y) t‖ ≤ ε⁻¹ * ‖F (q,y) t‖ := by
    rw [he q hq y,ContinuousMap.smul_apply,smul_smul,norm_smul,Real.norm_of_nonneg
      (mul_nonneg (weight_pos y).le (inv_nonneg.mpr (wide_pos ε y).le))]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← div_eq_mul_inv,div_le_iff₀ (wide_pos ε y)]
    exact weight_le_wide h₀ h₁ y
  have hm (t : J) : AEStronglyMeasurable (fun y => weight y • u (q,y) t) volume := by
    have h₂ : AEStronglyMeasurable (fun y => (weight y * (wide ε y)⁻¹) • F (q,y) t) volume :=
      ((weight_smooth.continuous.mul ((wide_smooth ε).continuous.inv₀ fun y =>
        (wide_pos ε y).ne')).aestronglyMeasurable).smul (hF.memLp hq t).1.aestronglyMeasurable
    refine h₂.congr (.of_forall fun y => ?_)
    change (weight y * (wide ε y)⁻¹) • F (q,y) t = weight y • u (q,y) t
    rw [he q hq y,ContinuousMap.smul_apply,smul_smul]
  refine ⟨max (ε⁻¹ * ‖V (q,0)‖) (ε⁻¹ * C),fun t => ⟨?_,?_,fun y => ?_⟩⟩
  · exact (hF.memLp hq t).1.of_le_mul (hm t) (.of_forall (hle t))
  · have h₂ := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume) (.of_forall (hle t)) 2
    refine h₂.trans ((mul_le_mul_right (hF.memLp hq t).2 _).trans ?_)
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr h₀.le)]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have h₂ := hle t y
    rw [norm_smul,Real.norm_of_nonneg (weight_pos y).le] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_left (hC t y) (inv_nonneg.mpr h₀.le))

/-- The derivative of a weighted quotient. -/
theorem quotient_fderiv {ε : ℝ} {F : Q × X → C(J,W)} {p : Q × X} (hF : DifferentiableAt ℝ F p)
    (m : Q × X) : fderiv ℝ (fun p => (wide ε p.2)⁻¹ • F p) p m =
      (wide ε p.2)⁻¹ • (fderiv ℝ F p m + (-slope ε m.2 p.2) • F p) := by
  have h₁ : HasFDerivAt (fun p : Q × X => (wide ε p.2)⁻¹)
      (-((wide ε p.2)^2)⁻¹ • (fderiv ℝ (wide ε) p.2).comp (.snd ℝ Q X)) p :=
    (hasDerivAt_inv (wide_pos ε p.2).ne').comp_hasFDerivAt p
      ((((wide_smooth ε).differentiable (by simp)) p.2).hasFDerivAt.comp p hasFDerivAt_snd)
  have h₂ : HasFDerivAt (fun p : Q × X => (wide ε p.2)⁻¹ • F p) _ p := h₁.smul hF.hasFDerivAt
  rw [h₂.fderiv]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_snd',slope_eq,smul_add,smul_smul,
    smul_eq_mul]
  congr 2
  have := (wide_pos ε p.2).ne'
  field_simp

variable [FirstCountableTopology J] [CompleteSpace W]

/-- Weighted functions are closed under derivatives in all directions. -/
theorem dir (h : Weighted O u) (hO : IsOpen O) (m : Q × X) : Weighted O (dir m u) := by
  obtain ⟨ε,h₀,h₁,V,F,hF,he⟩ := h
  have hc : ContDiff ℝ ∞ fun y => -slope ε m.2 y :=
    (contDiff_const.mul ((slope_smooth m.2).comp
      (profile_smooth.comp (contDiff_const_smul ε)))).neg
  have hs : ContDiff ℝ ∞ fun p : ℝ × X => -(ε * (p.1 * inner ℝ p.2 m.2)) :=
    (contDiff_const.mul (slope_smooth m.2)).neg
  have hb : Uniform (O ×ˢ (univ : Set X)) fun (p : Q × X) (z : J × X) => -slope ε m.2 (z.2+p.2) :=
    (Tame.planar hc (fun n => wide_bounds ε hs n) _).uniform (hO.prod isOpen_univ)
  obtain ⟨V',F',hF',he'⟩ := hF.mul hO (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] W →L[ℝ] W)
    (b := fun _ p => -slope ε m.2 p.2) hb
  refine ⟨ε,h₀,h₁,_,_,(hF.dir hO m).add hF',fun q hq y => ?_⟩
  have h₂ : O ×ˢ (univ : Set X) ∈ 𝓝 (q,y) := (hO.prod isOpen_univ).mem_nhds ⟨hq,mem_univ _⟩
  have h₃ : u =ᶠ[𝓝 (q,y)] fun p => (wide ε p.2)⁻¹ • F p := by
    filter_upwards [h₂] with p hp using he p.1 hp.1 p.2
  have h₄ : F' (q,y) = (-slope ε m.2 y) • F (q,y) :=
    ContinuousMap.ext fun t => he' q hq y t
  rw [Differentiation.dir,h₃.fderiv_eq,quotient_fderiv ((hF.smooth.contDiffAt h₂).differentiableAt
    (by simp)),h₄]
  rfl

end Weighted

end General

theorem weight_memLp : MemLp (fun y : X => weight y ^ (-(3/2 : ℝ))) 2 volume := by
  have hc : Continuous fun y : X => weight y ^ (-(3/2 : ℝ)) :=
    weight_smooth.continuous.rpow_const fun y => Or.inl (weight_pos y).ne'
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr ?_
  have h₁ := integrable_rpow_neg_one_add_norm_sq (E := X) (μ := volume) (r := 3)
    (by simp; norm_num)
  refine h₁.congr (.of_forall fun y => ?_)
  dsimp only
  have h₂ : (0:ℝ) ≤ 1 + ‖y‖^2 := by positivity
  rw [Real.norm_of_nonneg (weight_rpow_pos y _).le,weight,Real.sqrt_eq_rpow,
    ← Real.rpow_mul h₂,← Real.rpow_two ((1 + ‖y‖^2) ^ _),← Real.rpow_mul h₂]
  norm_num

end Curvature.Optical.MassiveShear.Differentiation
