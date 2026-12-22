import Curvature.Dispersive.Phase.Angular
import Curvature.Optical.NormalizedPhase.Norms
import Curvature.Optical.NormalizedPhase.Product

/-!
# Normalized phases on a normal product

Definition `st:fd119-1:phase`. The phase is a total representative on `ℝ × ℝ³ × S²`,
smooth on `I × ℝ³ × S²` by local extensions. A slice vector is an element of `ℝ³`, read as
`(0,X)` in spacetime. The screen forms are given on the whole slice, with
`X ↦ X - g(X,V)V` in each slot, and have the formulas of the text on the screen `V^⊥`.
Angular derivatives are taken at a fixed spacetime point by `Dispersive.angularD`.
The optical map is `NormalData.Ψ`, with values in `ℝ ⊕ T*_ωS²` and the dual round norm.
-/

open Filter Set
open scoped Curvature.Optical.Slab ContDiff Manifold Topology Matrix.Norms.L2Operator
open scoped RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.NormalizedPhase

open Angular (Sphere Space planeAt)
open NormalData (Event Family Model)
open Dispersive (angularD)
open Chart (Form Lin)

variable {τ m : ℝ} {I : Set ℝ}

namespace Product

variable (P : Product τ m I) (U : Family) (p : Event) (θ : Sphere)

/-- The derivative of the phase along the unit normal. -/
def TU : ℝ := (P.n p)⁻¹ * derivWithin (fun s => U (s,p.2,θ)) I p.1

/-- The slice gradient of the phase. -/
def grad : Space := P.slope (fun q => U (q.1,q.2,θ)) p

/-- The null lapse `b = |∇U|⁻¹`. -/
def b : ℝ := (P.length p (P.grad U p θ))⁻¹

/-- The unit normal `V = b∇U` of the sections. -/
def V : Space := P.b U p θ • P.grad U p θ

/-- The null generator `L = T + V`. -/
def L : Event := P.T p + (0,P.V U p θ)

/-- The incoming null vector `B = T - V`. -/
def B : Event := P.T p - (0,P.V U p θ)

/-- The screen `P = V^⊥` in the tangent space of the slice. -/
def screen : Submodule ℝ Space := LinearMap.ker (P.h p (P.V U p θ)).toLinearMap

/-- The projection `X ↦ X - g(X,V)V` of a slice vector to the screen. -/
def proj : Space →L[ℝ] Space :=
  .id ℝ Space - (P.h p (P.V U p θ)).smulRight (P.V U p θ)

/-- The induced metric of the screen. -/
def gamma : LinearMap.BilinForm ℝ (P.screen U p θ) :=
  (P.h p).toBilinForm.compl₁₂ (P.screen U p θ).subtype (P.screen U p θ).subtype

/-- The coefficient `d = k(V,V) - g(a,V)`. -/
def d : ℝ := P.k p (P.V U p θ) (P.V U p θ) - P.h p (P.a p) (P.V U p θ)

/-- The form `κ = k(V,·)` on the screen. -/
def kappa : Lin Space ℝ := (P.k p (P.V U p θ)).comp (P.proj U p θ)

/-- The form `κ̄ = κ - g(a,·)` on the screen. -/
def kappaBar : Lin Space ℝ := P.kappa U p θ - (P.h p (P.a p)).comp (P.proj U p θ)

/-- The null second form `χ(X,Y) = g(D_X L,Y)` on the screen. -/
def chi : Form Space :=
  (P.second (fun q => P.L U q θ) p).bilinearComp (P.proj U p θ) (P.proj U p θ)

/-- The screen part of the spacetime differential of `log b`. -/
def dlogb : Lin Space ℝ :=
  (fderivWithin ℝ (fun q => Real.log (P.b U q θ)) P.slab p).comp
    ((ContinuousLinearMap.inr ℝ ℝ Space).comp (P.proj U p θ))

/-- The torsion `ζ = κ + d_P log b`. -/
def zeta : Lin Space ℝ := P.kappa U p θ + P.dlogb U p θ

/-- The square-sum norm of χ on the screen. -/
def chiNorm : ℝ := formNorm (P.h p) (P.chi U p θ)

/-- The dual norm of a screen form. -/
def dualNorm (α : Event → Sphere → Lin Space ℝ) : ℝ := covectorNorm (P.h p) (α p θ)

/-- The angular derivative `W_v = d_ωV[v]`, a slice vector at p. -/
def W : planeAt θ →L[ℝ] Space := angularD (P.V U p) θ

/-- The function `f_v = d_ωU[v]`. -/
def f (_ : Product τ m I) (U : Family) (p : Event) (θ : Sphere) : planeAt θ →L[ℝ] ℝ :=
  angularD (fun ν => U (p.1,p.2,ν)) θ

/-- The angular derivative `q_v = d_ω log b[v]`. -/
def q : planeAt θ →L[ℝ] ℝ := angularD (fun ν => Real.log (P.b U p ν)) θ

/-- The angular Gram form `G(v,w) = g(W_v,W_w)`. -/
def G : planeAt θ →L[ℝ] planeAt θ →L[ℝ] ℝ := (P.h p).bilinearComp (P.W U p θ) (P.W U p θ)

/-- The distance of the angular Gram form to the round metric. -/
def gramDefect : ℝ := ‖P.G U p θ - innerSL ℝ‖

end Product

/-- A normalized phase, jointly smooth with `TU = -|∇U| < 0` on the product. -/
structure Phase (P : Product τ m I) (U : Family) : Prop where
  smooth : Slab.SmoothParam Model I U
  equation : ∀ p ∈ P.slab, ∀ θ, P.TU U p θ = -P.length p (P.grad U p θ)
  negative : ∀ p ∈ P.slab, ∀ θ, P.TU U p θ < 0

end Curvature.Optical.NormalizedPhase
