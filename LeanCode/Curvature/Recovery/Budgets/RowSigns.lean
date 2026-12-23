import Curvature.ProductSlab.ShortWave.Result
import Curvature.Recovery.ForcingClasses.CurlDual

/-!
# Constant multiples of a scalar entry

For Theorem `st:a20-reference-budgets:main`. Let `φ` have the path `y` and the source `F`, and let
`c` be a real number. Then `cφ` has the path `cy` and the source `cF`. The initial coefficient, the
corrected source and every birth coefficient are linear in the data. If `G` is a strongly measurable
version of the corrected source of `φ`, then `cG` is one for `cφ`, and all coefficients are
multiplied by `c`. For `c = ±1` the budgets agree. This is used for the row signs between lowered
entries and entries with the first index raised.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.ProductSlab

open Angular (Space)
open Impulse (ShortChart ShortData shrink windowIn windowLeft)
open Optical.NormalizedPhase.Interval
open Restart.Completed (HomOne Graph valueL valueL_apply)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- The class in `L⁶` of a real multiple -/
theorem value_real_smul {u : HomOne} {f : Space → ℝ} (c : ℝ)
    (h : u.value =ᵐ[volume] fun x => (f x : ℂ)) :
    ((c : ℂ) • u).value =ᵐ[volume] fun x => ((c * f x : ℝ) : ℂ) := by
  rw [← valueL_apply,map_smul,valueL_apply]
  filter_upwards [h,Lp.coeFn_smul (c : ℂ) u.value] with x h₁ h₂
  rw [h₂,Pi.smul_apply,h₁,smul_eq_mul,Complex.ofReal_mul]

section Entry

variable {S : ℝ} {θ : Ioc (0:ℝ) 1} {D : Framed S} {φ : D.full.J × Space → ℝ}
  {y : C(Icc 0 S, Graph θ)} {F : HomForcing 0 S}

/-- A real multiple of an entry has the multiples of the path and of the source. -/
theorem Entry.scale (H : Entry D φ y F) (c : ℝ) :
    Entry D (fun p => c * φ p) ((c : ℂ) • y) ((c : ℂ) • F) where
  smooth := (SmoothScalar.constant c).mul H.smooth
  position t := by
    rw [ContinuousMap.smul_apply,map_smul]
    exact value_real_smul c (H.position t)
  velocity t := by
    rw [ContinuousMap.smul_apply,map_smul]
    refine (value_real_smul c (H.velocity t)).trans (.of_forall fun x => ?_)
    exact congrArg Complex.ofReal (DFunLike.congr_fun
      (Coarea.mvfderiv_scale c (H.smooth.mdifferentiable (t,x))) _).symm
  source := by
    filter_upwards [H.source,ae_window (W := D.full) (Lp.coeFn_smul (c : ℂ) F)] with t h₁ h₂
    rw [h₂,Pi.smul_apply]
    refine (value_real_smul c h₁).trans (.of_forall fun x => ?_)
    exact congrArg Complex.ofReal
      (Recovery.ForcingClasses.box_const_mul (D.setting D.full) H.smooth c (t,x)).symm

end Entry

section Coefficients

variable {S : ℝ} {D : Data S} {Λ K ε M θ N C_S Kb : ℝ} {h : ShortChart D Λ K ε M θ N}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [TopologicalSpace.SeparableSpace X] (Q : ShortData h C_S Kb X) (I : Window S)
  (y : C(Icc 0 S, Graph (chartWeight θ))) (F : HomForcing 0 S)

/-- The corrected source is linear in the data. -/
theorem corrected_smul (c : ℂ) :
    Q.corrected I (leftOf I (c • y),shrink I.sub (c • F)) =
      c • Q.corrected I (leftOf I y,shrink I.sub F) := by
  rw [← map_smul,Prod.smul_mk,map_smul]
  rfl

/-- Multiples of a version of the corrected source are versions for the multiple of the data. -/
theorem version_smul (c : ℂ) {G : ℝ → HomOne}
    (hG : G =ᵐ[stripTime I.a I.b] Q.corrected I (leftOf I y,shrink I.sub F)) :
    (fun s => c • G s) =ᵐ[stripTime I.a I.b]
      Q.corrected I (leftOf I (c • y),shrink I.sub (c • F)) := by
  rw [corrected_smul]
  filter_upwards [hG,Lp.coeFn_smul c (Q.corrected I (leftOf I y,shrink I.sub F))] with s h₁ h₂
  rw [h₂,Pi.smul_apply,h₁]

/-- All coefficients are linear in the data and in the version of the corrected source. -/
theorem signed_smul (c : ℂ) (G : ℝ → HomOne) :
    Q.signed I (leftOf I (c • y)) (fun s => c • G s) = c • Q.signed I (leftOf I y) G := by
  funext γ
  rcases γ with σ | q
  · change FixedPhase.pairedInput Q.impulse σ (Q.initial I (c • leftOf I y)) = _
    rw [map_smul,map_smul]
    rfl
  · change FixedPhase.pairedInput Q.impulse q.1 (Q.impulse.coefficient _ (c • G q.2)) = _
    rw [map_smul,map_smul]
    rfl

theorem signedBudget_smul (c : ℂ) (G : ℝ → HomOne) :
    Q.signedBudget I (leftOf I (c • y)) (fun s => c • G s) =
      ‖c‖ * Q.signedBudget I (leftOf I y) G := by
  rw [ShortData.signedBudget,signed_smul,ShortData.signedBudget,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun γ => norm_smul c _)

end Coefficients

end Curvature.ProductSlab
