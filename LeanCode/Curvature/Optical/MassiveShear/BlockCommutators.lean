import Curvature.Optical.MassiveShear.BlockRules
import Curvature.Optical.MassiveShear.CommutatorBounds
import Curvature.Optical.Hodge.Operators.Contraction

/-!
# Commutators of the block expression

The last assertion of `st:a19-massive-shear:commutators`. The expression `D(X,V)` contracts the pair
of derivative arrays by `√2(-stf,tr₁₂)`. The projected derivatives commute with this contraction,
and its norm is at most two. In an orthonormal pair it is the contraction of the operator `block₂`.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Bel.Null (Index)
open Chart (Form Lin)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A}

/-- The contraction `(S,T) ↦ √2(-T|_stf,tr₁₂ S)` of a pair of derivative arrays. -/
def contraction (P : PositivePhase D G O) (p : ℝ × M) (θ : A) (S : (ℝ × E) [×3]→L[ℝ] ℝ)
    (T : (ℝ × E) [×2]→L[ℝ] ℝ) : ((ℝ × E) [×2]→L[ℝ] ℝ) × ((ℝ × E) [×1]→L[ℝ] ℝ) :=
  (√2 • -(P.jet p θ).stf T,√2 • D.contract p 0 0 S)

/-- The differential expression `D(X,V) = √2(𝒟₂⋆V,div X)` on the cuts, with
`𝒟₂⋆V = -(d_P V)|_stf` and `div X = tr₁₂ d_P X`. -/
def blockExpr (P : PositivePhase D G O) (θ : A) (X : ℝ × M → (ℝ × E) [×2]→L[ℝ] ℝ)
    (V : ℝ × M → (ℝ × E) [×1]→L[ℝ] ℝ) (p : ℝ × M) :
    ((ℝ × E) [×2]→L[ℝ] ℝ) × ((ℝ × E) [×1]→L[ℝ] ℝ) :=
  contraction P p θ (P.nabla θ X p) (P.nabla θ V p)

variable {P : PositivePhase D G O} {p : ℝ × M} {θ : A}

theorem contraction_sub (S S' : (ℝ × E) [×3]→L[ℝ] ℝ) (T T' : (ℝ × E) [×2]→L[ℝ] ℝ) :
    contraction P p θ (S - S') (T - T') =
      contraction P p θ S T - contraction P p θ S' T' := by
  refine Prod.ext ?_ ?_
  · change √2 • -(P.jet p θ).stf (T - T') = √2 • -(P.jet p θ).stf T - √2 • -(P.jet p θ).stf T'
    rw [Jet.stf_sub]
    module
  · change √2 • D.contract p 0 0 (S - S') = √2 • D.contract p 0 0 S - √2 • D.contract p 0 0 S'
    rw [NormalSlab.contract,map_sub,smul_sub]
    rfl

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
    {X : ℝ × M → A → (ℝ × E) [×2]→L[ℝ] ℝ} {V : ℝ × M → A → (ℝ × E) [×1]→L[ℝ] ℝ}
include hp hθ

/-- `[D_Z,D](X,V) = √2(-[D_Z,d_P]V|_stf,tr₁₂[D_Z,d_P]X)`. -/
theorem radial_block (hX : P.ScreenField X) (hV : P.ScreenField V) :
    (P.DP θ (fun p => (blockExpr P θ (fun p => X p θ) (fun p => V p θ) p).1) p (radial P θ p),
      P.DP θ (fun p => (blockExpr P θ (fun p => X p θ) (fun p => V p θ) p).2) p (radial P θ p)) -
        blockExpr P θ (fun p => P.DP θ (fun p => X p θ) p (radial P θ p))
          (fun p => P.DP θ (fun p => V p θ) p (radial P θ p)) p =
      contraction P p θ (radialCommutator P X p θ) (radialCommutator P V p θ) := by
  have h₁ := hX.nabla
  have h₂ := hV.nabla
  have hr (T : (ℝ × E) [×2]→L[ℝ] ℝ) : √2 • -T = (-√2) • T := by module
  rw [radialCommutator,radialCommutator,contraction_sub]
  refine congrArg (· - _) (Prod.ext ?_ ?_)
  · change P.DP θ (fun p => √2 • -(P.jet p θ).stf (P.nabla θ (fun p => V p θ) p)) p _ =
      √2 • -(P.jet p θ).stf _
    simp only [hr]
    rw [DP_const_smul hp hθ h₂.stf,DP_stf hp hθ h₂]
  · change P.DP θ (fun p => √2 • D.contract p 0 0 (P.nabla θ (fun p => X p θ) p)) p _ =
      √2 • D.contract p 0 0 _
    rw [DP_const_smul hp hθ (h₁.contract 0 0),DP_contract hp hθ h₁]

/-- `[D_ω,D](X,V) = √2(-[D_ω,d_P]V|_stf,tr₁₂[D_ω,d_P]X)`. -/
theorem angular_block (ϑ : TangentSpace 𝓘(ℝ,G) θ) (hX : P.ScreenField X) (hV : P.ScreenField V) :
    (P.dang p (fun θ => (blockExpr P θ (fun p => X p θ) (fun p => V p θ) p).1) θ ϑ,
      P.dang p (fun θ => (blockExpr P θ (fun p => X p θ) (fun p => V p θ) p).2) θ ϑ) -
        blockExpr P θ (fun p => P.dang p (X p) θ ϑ) (fun p => P.dang p (V p) θ ϑ) p =
      contraction P p θ (angularCommutator P X p θ ϑ) (angularCommutator P V p θ ϑ) := by
  have h₁ := hX.nabla
  have h₂ := hV.nabla
  have hr (T : (ℝ × E) [×2]→L[ℝ] ℝ) : √2 • -T = (-√2) • T := by module
  rw [angularCommutator,angularCommutator,contraction_sub]
  refine congrArg (· - _) (Prod.ext ?_ ?_)
  · change P.dang p (fun θ => √2 • -(P.jet p θ).stf (P.nabla θ (fun p => V p θ) p)) θ ϑ =
      √2 • -(P.jet p θ).stf _
    simp only [hr]
    rw [dang_const_smul hp hθ ϑ h₂.stf,dang_stf hp hθ ϑ h₂]
  · change P.dang p (fun θ => √2 • D.contract p 0 0 (P.nabla θ (fun p => X p θ) p)) θ ϑ =
      √2 • D.contract p 0 0 _
    rw [dang_const_smul hp hθ ϑ (h₁.contract 0 0),dang_contract hp hθ ϑ h₁]

end Curvature.Optical.MassiveShear
