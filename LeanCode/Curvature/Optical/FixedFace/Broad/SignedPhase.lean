import Curvature.Optical.AngularGeometry.CurvatureFields
import Curvature.Optical.AngularGeometry.SphereAngles
import Curvature.Optical.FixedFace.Broad.Inputs
import Curvature.Optical.FixedFace.Ordinary.Represent

/-!
# The increasing phase of a branch

For `st:fd114-1:face` and `st:first-angular:broad-transfer:main`. On either branch `u = -U` is an
increasing phase on the normal product of the slab, at all angles at once. At each angle its null
lapse, normal, null frame, screen projection and connection coefficients are the signed fields of U
with values extended by the screen projection, the caps included.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open AngularGeometry AngularGeometry.NormalSlab
open Angular (Sphere ChartPlane)
open Bel (ChartPoint ChartSpace)
open Chart (Form)
open NormalData (Family)
open NormalizedPhase (Product)
open Projection

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η}

theorem product_grad (f : ChartPoint → ℝ) (p : ChartPoint) :
    B.product.grad p f = grad B f p := by
  change gradient 𝓘(ℝ,ChartSpace) (B.product.h p.1) (fun x => f (p.1,x)) p.2 = _
  rw [gradient,mvfderiv,mfderiv_eq_fderiv]
  rfl

theorem grad_opposite (f : ChartPoint → ℝ) (p : ChartPoint) : grad B (-f) p = -grad B f p := by
  rw [grad,grad]
  change (B.g p).inverse (fderiv ℝ (fun x => -f (p.1,x)) p.2) = _
  rw [fderiv_fun_neg,map_neg]

theorem length_opposite (p : ChartPoint) (v : ChartSpace) : length B p (-v) = length B p v := by
  rw [length,length,map_neg,map_neg,neg_apply,neg_neg]

/-- The derivative on the slab depends on the values on the slab alone. -/
theorem derivative_congr {Y Y' : ChartPoint → ChartPoint} (h : EqOn Y Y' (Lapse.slab S))
    {p : ChartPoint} (hp : p ∈ Lapse.slab S) : B.derivative Y p = B.derivative Y' p := by
  rw [Lapse.Fields.derivative,Lapse.Fields.derivative,fderivWithin_congr h (h hp),h hp]

section Constructor

variable {U : Family} (h : NormalizedPhase.Phase (product B) U) (θ : Sphere)

theorem opposite_rate (p : ChartPoint) :
    B.product.rate p (fun q => -U (q.1,q.2,θ)) = -(product B).TU U p θ := by
  change _ * derivWithin (fun s => -U (s,p.2,θ)) (Icc 0 S) p.1 = _
  rw [derivWithin.fun_neg,mul_neg]
  rfl

variable (B) in
theorem opposite_length (U : Family) (p : ChartPoint) :
    B.product.length p (B.product.grad p fun q => -U (q.1,q.2,θ)) =
      (product B).length p ((product B).grad U p θ) := by
  have h₁ : B.product.grad p (fun q => -U (q.1,q.2,θ)) = -grad B (angle U θ) p :=
    (product_grad _ p).trans (grad_opposite (angle U θ) p)
  rw [h₁,← grad_angle,length_product]
  exact length_opposite p _

/-- The increasing phase `u = -U` of a normalized phase, at all angles. -/
def increasing : SpherePhase B.product where
  isOpen := isOpen_univ
  u q := -U q
  smooth χ hχ ψ hψ t ht x hx θ hθ :=
    (Slab.product_iff.mp h.smooth χ hχ ψ hψ t ht x hx θ hθ.1).postcomp ⟨ht,mem_univ _⟩
      isOpen_univ (mem_univ _) contDiff_neg.contDiffOn
  equation p hp θ _ := by
    rw [opposite_rate θ p,opposite_length B θ U p,h.equation p ⟨hp,mem_univ _⟩ θ,neg_neg]
  positive p hp θ _ := by
    rw [opposite_rate θ p]
    exact neg_pos.mpr (h.negative p ⟨hp,mem_univ _⟩ θ)

/-- The null lapse of the increasing phase is the one of U at every angle. -/
theorem increasing_b {p : ChartPoint} (hp : p ∈ Lapse.slab S) :
    (increasing h).b p θ = (product B).b U p θ := by
  change (B.product.rate p fun q => -U (q.1,q.2,θ))⁻¹ = _
  rw [opposite_rate θ p,h.equation p hp θ,neg_neg]
  rfl

/-- The normal of the increasing phase is `V = b∇U` at every angle. -/
theorem increasing_N {p : ChartPoint} (hp : p ∈ Lapse.slab S) :
    (increasing h).N p θ = (0,(product B).V U p θ) := by
  refine Prod.ext rfl ?_
  change -((increasing h).b p θ • B.product.grad p fun q => -U (q.1,q.2,θ)) = _
  have hg : (B.product.grad p fun q => -U (q.1,q.2,θ)) = -grad B (angle U θ) p :=
    (product_grad _ p).trans (grad_opposite (angle U θ) p)
  rw [increasing_b h θ hp,hg,smul_neg,neg_neg,← grad_angle]
  rfl

end Constructor

namespace Charts

/-- At the angle θ the phase P is `-U` for the phase U of the fixed face data. -/
def Opposite (C : Charts B K) (P : SpherePhase B.product) (θ : Sphere) : Prop :=
  P.phase θ = -C.U

variable {C : Charts B K} {P : SpherePhase B.product} {θ : Sphere} {p : ChartPoint}

namespace Opposite

variable (hC : C.Opposite P θ) (hp : p ∈ Lapse.slab S)
include hC

theorem gradU : P.gradU p θ = -grad B C.U p := by
  rw [PositivePhase.gradU,hC,product_grad,grad_opposite]

include hp

theorem b : P.b p θ = FixedFace.b B C.U p := by
  rw [PositivePhase.b,P.rate_eq hp.1 (mem_univ θ),hC.gradU]
  exact congrArg Inv.inv (length_opposite p _)

theorem N : P.N p θ = (0,V B C.U p) := by
  refine Prod.ext rfl ?_
  change -(P.b p θ • P.gradU p θ) = _
  rw [hC.b hp,hC.gradU,smul_neg,neg_neg]
  rfl

theorem L : P.L p θ = FixedFace.L B C.U p := congrArg (B.T p + ·) (hC.N hp)

theorem Lbar : P.B p θ = FixedFace.Lbar B C.U p := congrArg (B.T p - ·) (hC.N hp)

/-- The projection onto the screen, which vanishes on T. -/
theorem proj (X : ChartPoint) : P.proj p θ X = (0,C.screenPart p X) := by
  have hn := (B.n_pos hp).ne'
  have h₁ : B.metric p X (B.T p) = -(B.n p * X.1) :=
    ((P.laws hp.1 (mem_univ θ)).symm X (B.T p)).trans (T_pair _ _)
  have h₂ : B.metric p X (0,V B C.U p) = B.g p (V B C.U p) X.2 := by
    rw [Lapse.Fields.metric_apply,mul_zero,zero_add]
    exact B.symmetric p hp _ _
  have h : P.proj p θ X = X + B.metric p X (B.T p) • B.T p -
      B.metric p X (P.N p θ) • P.N p θ := rfl
  rw [h,hC.N hp,h₁,h₂]
  refine Prod.ext ?_ ?_
  · change X.1 + -(B.n p * X.1) * (B.n p)⁻¹ - _ * 0 = 0
    field_simp
    ring
  · change X.2 + -(B.n p * X.1) • (0 : ChartSpace) - _ = _
    rw [smul_zero,add_zero]
    rfl

/-! ### The first order fields -/

theorem kappa (X : ChartPoint) : (P.jet p θ).kappa X = C.kappa p (C.screenPart p X) := by
  change (P.jet p θ).k (P.N p θ) (P.proj p θ X) = _
  rw [hC.N hp,hC.proj hp]
  rfl

theorem v (X : ChartPoint) : (P.jet p θ).v X = acceleration B p (C.screenPart p X) := by
  change (P.jet p θ).dn (P.proj p θ X) = _
  rw [hC.proj hp]
  rfl

theorem kappaBar (X : ChartPoint) : (P.jet p θ).U X = C.kappaBar p (C.screenPart p X) :=
  congrArg₂ (· - ·) (hC.kappa hp X) (hC.v hp X)

theorem eta (X Y : ChartPoint) :
    (P.jet p θ).eta X Y = B.product.k p (C.screenPart p X) (C.screenPart p Y) := by
  change (P.jet p θ).k (P.proj p θ X) (P.proj p θ Y) = _
  rw [hC.proj hp,hC.proj hp]
  rfl

theorem delta : (P.jet p θ).delta = C.delta p := by
  change (P.jet p θ).k (P.N p θ) (P.N p θ) = _
  rw [hC.N hp]
  rfl

theorem qn : (P.jet p θ).qn = C.accNormal p := by
  change (P.jet p θ).dn (P.N p θ) = _
  rw [hC.N hp]
  rfl

theorem d : (P.jet p θ).d = C.deltaMinus p := congrArg₂ (· - ·) (hC.delta hp) (hC.qn hp)

theorem nu : (P.jet p θ).nu = C.deltaPlus p := congrArg₂ (· + ·) (hC.delta hp) (hC.qn hp)

theorem db (X : ChartPoint) : (P.jet p θ).db X =
    fderivWithin ℝ (fun y => Real.log (FixedFace.b B C.U y)) (Lapse.slab S) p X := by
  have h : EqOn (P.logb θ) (fun y => Real.log (FixedFace.b B C.U y)) (Lapse.slab S) :=
    fun q hq => congrArg Real.log (hC.b hq)
  exact DFunLike.congr_fun (fderivWithin_congr h (h hp)) X

theorem zeta (X : ChartPoint) : (P.jet p θ).zeta X = C.zeta p (C.screenPart p X) := by
  change (P.jet p θ).kappa X + (P.jet p θ).db (P.proj p θ X) = _
  rw [hC.kappa hp,hC.proj hp,hC.db hp]
  rfl

theorem DL (X : ChartPoint) : (P.jet p θ).DL X = B.derivative (FixedFace.L B C.U) p X := by
  change B.product.cov p (fun q => P.L q θ) X = _
  rw [B.product_cov,derivative_congr (fun q hq => hC.L hq) hp]

theorem chi (X Y : ChartPoint) :
    (P.jet p θ).chi X Y = C.nullForm p (C.screenPart p X) (C.screenPart p Y) := by
  change B.metric p ((P.jet p θ).DL (P.proj p θ X)) (P.proj p θ Y) = _
  rw [hC.proj hp,hC.proj hp,hC.DL hp]
  rfl

end Opposite

end Charts

namespace SlabInputs

open NormalData (Sign)
open NormalizedPhase (AngularBasis)

variable {s h : ℝ} (I : SlabInputs K Λ s h η) (σ : Sign)

/-- The increasing phase `u = -εu_ε` of the branch ε. -/
def sphere : SpherePhase I.slab.product := increasing (I.phase σ)

theorem chart_opposite {θ : Sphere} (a : AngularBasis θ) : (I.chart σ a).Opposite (I.sphere σ) θ :=
  rfl

end SlabInputs

end Curvature.Optical.FixedFace
