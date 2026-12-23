import Curvature.LowReference.ExportGeometry.Flux
import Curvature.LowReference.NormalLabels.Charts
import Curvature.Strategy.Selected.Restriction

/-!
# The null lapse and the unit normal of the exported phases

For `st:fd180-6:geometry`. For the phase `v_σ^q = qσu_σ` of the export the null lapse is
`b_σ = |∇u_σ|⁻¹` and `∇v_σ^q/|∇v_σ^q| = qσN_σ`. In the labels these are the null lapse and the
unit normal of the phase pair on the framed product. So the angular derivatives of the normal have
the Gram form `G_σ = g_t(d_ωN_σ,d_ωN_σ)`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.LowReference.ExportGeometry

open Bel (ChartPoint)
open Harmonic (X)
open Optical.Lapse.Labels (push)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u

section Labels

variable (S : Strategy.Slab.{u}) (Ψ : X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero) {z : ChartPoint}
    (hz : z ∈ Optical.Lapse.slab S.τ) {φ : S.M → ℝ} (hφ : SmoothScalar A₄ φ)
    {f : ChartPoint → ℝ} (hf : ∀ y, f y = φ (S.coords Ψ y))
include hz

section Scalar
include hφ hf

/-- The slice gradient of a smooth function in the labels. -/
theorem gradient_push : push A₄ S.g S.t (S.coords Ψ) z (0,(S.framed Ψ).product.grad z f) =
    Coarea.sliceGradient A₄ S.g S.t φ (S.coords Ψ z) := by
  rw [show f = fun y => φ (S.coords Ψ y) from funext hf]
  exact Optical.Lapse.Labels.grad_push (S.coords_product Ψ) S.setting hφ hz

/-- Its length. -/
theorem length_push : (S.framed Ψ).product.length z ((S.framed Ψ).product.grad z f) =
    Coarea.slope A₄ S.g S.t φ (S.coords Ψ z) := by
  rw [show f = fun y => φ (S.coords Ψ y) from funext hf]
  exact Optical.Lapse.Labels.slope_push (S.coords_product Ψ) S.setting hφ hz

end Scalar

/-- The metric on two slice vectors with a common sign. -/
theorem pair_push {r : ℝ} (hr : r * r = 1) (a d : X) :
    S.g (S.coords Ψ z) (r • push A₄ S.g S.t (S.coords Ψ) z (0,a))
      (r • push A₄ S.g S.t (S.coords Ψ) z (0,d)) = (S.framed Ψ).g z a d := by
  have h₁ := Optical.Lapse.Labels.metric_push (S.coords_product Ψ) (e := S.setting.frame) hz
    (0,a) (0,d)
  have h₂ : (S.framed Ψ).metric z (0,a) (0,d) = (S.framed Ψ).g z a d := by
    rw [(S.framed Ψ).metric_apply]
    simp only [mul_zero,zero_add]
  rw [map_smul,map_smul,smul_apply,smul_smul,hr,one_smul]
  exact h₁.symm.trans h₂

end Labels

end Curvature.LowReference.ExportGeometry

namespace Curvature.LowReference.Selected.SelectedProduct

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Angular (Sphere identifyPlane planeAt)
open Bel (ChartPoint)
open Dispersive (angularD angularD_apply angularD_comp)
open Export
open ExportGeometry
open Harmonic (X)
open Initial.Annulus (Parameters)
open Optical.Lapse.Labels (push)
open Registration.UnitTime (sign)
open Strategy (Sign)
open Strategy.Provisional (PhasePair)
open Terminal (InputChoices PreparedInput)

local notation "A₄" => 𝓡∂ 4
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p} {N : BufferNumbers} {D : PreparedInput P}
    (R : SelectedProduct.{u} N D 1) (b : Bool) (σ : Sign)

/-- The spatial gradient of `v_σ^q` is `qσ∇u_σ`. -/
theorem exported_gradient (θ : Sphere) (q : R.M) :
    Coarea.sliceGradient A₄ R.g (R.signedClock b) (R.exportPhase b σ θ) q =
      (sign b * σ.val) • Coarea.sliceGradient A₄ R.g R.t (fun q => R.spacePhases.u σ (q,θ)) q :=
  (changed_gradient (R.toExport b) R.forward_maximal.space.slab.clock q).trans
    (Coarea.sliceGradient_scale _ ((R.spacePhases.signed σ θ).smooth_u.mdifferentiable q))

variable {Q : PhasePair (R.slab.framed R.label)}
    (hQ : ∀ (σ : Sign) (z : ChartPoint) (θ : Sphere),
      Q.u σ (z.1,z.2,θ) = R.spacePhases.u σ (R.slab.coords R.label z,θ))
    {z : ChartPoint} (hz : z ∈ Optical.Lapse.slab R.slab.τ) (θ : Sphere)
include hQ hz

/-- The slice gradient of `u_σ` in the labels. -/
theorem label_gradient : push A₄ R.slab.g R.slab.t (R.slab.coords R.label) z (0,Q.grad σ θ z) =
    Coarea.sliceGradient A₄ R.g R.t (fun q => R.spacePhases.u σ (q,θ))
      (R.slab.coords R.label z) :=
  gradient_push R.slab R.label hz (R.spacePhases.signed σ θ).smooth_u fun y => hQ σ y θ

/-- The null lapse of `v_σ^q` is the one of `u_σ`. -/
theorem exported_null : (R.exportedPhase b σ).b θ (R.slab.coords R.label z) =
    Q.nullLapse σ z θ :=
  congrArg Inv.inv ((R.exportPhase_slope b σ θ _).trans (length_push R.slab R.label hz
    (R.spacePhases.signed σ θ).smooth_u fun y => hQ σ y θ).symm)

/-- The unit normal of `v_σ^q` is `qσN_σ`. -/
theorem exported_unit : (R.exportedPhase b σ).N θ (R.slab.coords R.label z) =
    (sign b * σ.val) • push A₄ R.slab.g R.slab.t (R.slab.coords R.label) z
      (0,Q.unitNormal σ z θ) := by
  have h₁ : (0,Q.unitNormal σ z θ) = Q.nullLapse σ z θ • ((0,Q.grad σ θ z) : ChartPoint) :=
    Prod.ext (smul_zero _).symm rfl
  have h₂ : (R.exportedPhase b σ).N θ (R.slab.coords R.label z) =
      (R.exportedPhase b σ).b θ (R.slab.coords R.label z) •
        Coarea.sliceGradient A₄ R.g (R.signedClock b) (R.exportPhase b σ θ)
          (R.slab.coords R.label z) := by
    refine (congrArg Neg.neg (neg_smul _ _)).trans (neg_neg _)
  rw [h₂,R.exported_null b σ hQ hz,h₁,map_smul,R.label_gradient σ hQ hz,smul_comm]
  exact congrArg _ (R.exported_gradient b σ θ _)

variable (hN : MDifferentiableAt (𝓡 2) 𝓘(ℝ,X) (Q.unitNormal σ z) θ)
include hN

/-- The angular derivatives of the unit normal of `v_σ^q` are `qσd_ωN_σ`. -/
theorem exported_angular (v : TangentSpace (𝓡 2) θ) :
    (R.exportedPhase b σ).angularN θ (R.slab.coords R.label z) v =
      (sign b * σ.val) • push A₄ R.slab.g R.slab.t (R.slab.coords R.label) z
        (0,angularD (Q.unitNormal σ z) θ (identifyPlane θ v)) := by
  let L₀ : X →ₗ[ℝ] E₄ := (sign b * σ.val) •
    (push A₄ R.slab.g R.slab.t (R.slab.coords R.label) z).comp (LinearMap.inr ℝ ℝ X)
  let L : X →L[ℝ] E₄ := L₀.toContinuousLinearMap
  let f : Sphere → E₄ := fun ν => (R.exportedPhase b σ).N ν (R.slab.coords R.label z)
  have hf : f = L ∘ Q.unitNormal σ z := funext fun ν => R.exported_unit b σ hQ hz ν
  have h : angularD f θ (identifyPlane θ v) =
      L (angularD (Q.unitNormal σ z) θ (identifyPlane θ v)) := by
    rw [hf,angularD_comp L.differentiableAt hN,L.fderiv]
  exact (angularD_apply f θ v).symm.trans h

/-- The Gram form of the angular derivatives is `G_σ`. -/
theorem exported_gram (v w : TangentSpace (𝓡 2) θ) :
    R.g (R.slab.coords R.label z) ((R.exportedPhase b σ).angularN θ (R.slab.coords R.label z) v)
      ((R.exportedPhase b σ).angularN θ (R.slab.coords R.label z) w) =
        Q.normalGram σ z θ (identifyPlane θ v) (identifyPlane θ w) := by
  rw [R.exported_angular b σ hQ hz θ hN,R.exported_angular b σ hQ hz θ hN]
  exact pair_push R.slab R.label hz (factor_square b σ) _ _

end Curvature.LowReference.Selected.SelectedProduct
