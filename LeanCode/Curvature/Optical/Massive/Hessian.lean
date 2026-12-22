import Curvature.Optical.Massive.Hessian.Testing
import Curvature.Optical.Massive.Hessian.Contraction
import Curvature.Optical.Massive.Hessian.Density

/-!
# One equation for the covariant gradient

Lemma `st:a16-massive:hessian`. The unshifted commutator extends
from smooth compact representatives by continuity of all operators
for compact testing. The resulting equation works with every constant
complex shift, in particular both massive signs. No global bound on
the coefficients or on their derivatives enters the argument.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Optical.Massive.Hessian

open Sharp (X)
open Sobolev Sobolev.VectorDistribution

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    (P : Plane) {D : Block W} (hd : D.Clifford)
include hd

theorem smooth_identity {F : X → W} (hF : ContDiff ℝ ∞ F) :
    let U := L1Loc.injection (L1Loc.ofFunction ℂ hF.continuous.locallyIntegrable)
    expr P D.extra (grad P D U) =
      grad P D (expr P D U) + scalar (gauss_smooth P) (matrix (C D) U) := by
  dsimp only
  rw [smooth_grad P D hF, smooth_expr P D.extra (D.grad_smooth P hF),
    smooth_expr P D hF, smooth_grad P D (D.expr_smooth P hF)]
  obtain ⟨h,hc⟩ := scalar_matrix_ordinary (gauss_smooth P) (C D)
    (hF.continuous.locallyIntegrable (μ := volume))
  rw [hc, ← map_add]
  apply congrArg L1Loc.injection
  apply L1Loc.ext
  refine (L1Loc.repr_ofFunction ℂ _).trans (EventuallyEq.trans ?_ (L1Loc.repr_add _ _).symm)
  refine EventuallyEq.trans ?_ ((L1Loc.repr_ofFunction ℂ _).add (L1Loc.repr_ofFunction ℂ h)).symm
  exact Eventually.of_forall fun x => smooth P hd x hF

theorem commutator (F : L1Loc 2 ℂ W) :
    expr P D.extra (grad P D (L1Loc.injection F)) =
      grad P D (expr P D (L1Loc.injection F)) +
      scalar (gauss_smooth P) (matrix (C D) (L1Loc.injection F)) := by
  let L := expr P D.extra ∘L grad P D ∘L L1Loc.injection
  let R := (grad P D ∘L expr P D ∘L L1Loc.injection) +
    (scalar (gauss_smooth P) ∘L matrix (C D) ∘L L1Loc.injection)
  have he : ⇑L = R := by
    funext z
    refine closure_minimal ?_ (isClosed_eq L.continuous R.continuous)
      (smooth_dense (W := W) (d := 2) z)
    rintro u ⟨f,hf,rfl⟩
    exact smooth_identity P hd hf
  exact congrFun he F

theorem identity (c : ℂ) (F : L1Loc 2 ℂ W) :
    let U := L1Loc.injection F
    let G := grad P D U
    let f := expr P D U + c • U
    expr P D.extra G + c • G =
      grad P D f + scalar (gauss_smooth P) (matrix (C D) U) := by
  dsimp only
  rw [map_add, map_smul, commutator P hd]
  abel

theorem represented (c : ℂ) (F f : L1Loc 2 ℂ W) (G : L1Loc 2 ℂ (Block.Extra W))
    (hf : D.weakExpr P F + c • L1Loc.injection F = L1Loc.injection f)
    (hG : ∀ i φ, (D.weakGrad P i F).val φ = (L1Loc.injection G).val φ i) :
    D.extra.weakExpr P G + c • L1Loc.injection G =
      grad P D (L1Loc.injection f) +
      scalar (gauss_smooth P) (matrix (C D) (L1Loc.injection F)) := by
  have he : grad P D (L1Loc.injection F) = L1Loc.injection G := by
    refine Subtype.ext (funext fun φ => PiLp.ext fun i => ?_)
    rw [grad_apply, component_ordinary, hG]
  have h := identity P hd c F
  dsimp only at h
  rw [he, expr_ordinary, expr_ordinary, hf] at h
  exact h

end Curvature.Optical.Massive.Hessian
