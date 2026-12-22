import Curvature.Initial.SelectedPerturbation.Mixed

/-!
# Signed spatial derivatives and shell words

Split the affine contribution from the unsigned spatial differential.
Its spatial derivative is zero. In the other sign, both arrays are
the negatives of their values at the antipodal direction.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Initial.SelectedPerturbation
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field)
open CapArea (Frame frame)
open Inversion (Seed Sign p q)
open Optical.NormalData (plus minus signs)
open Sobolev (axis directional)
open Coercivity (radial jet square size)
open PhysicalVelocity (angular derivative correction)
open FIO.Coercivity (AnnularBound)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {g h : Field} {u : Seed} {w : Sphere} {x : Space} {σ : Sign}
    {j n : ℕ} {a b C K ε : ℝ} {f : Sphere → ℝ}
local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

open Bounds (deviation)
open Optical (Dx)
open PhysicalVelocity (dq)

theorem q_minus (u : Seed) (x : Space) (w : Sphere) :
    q u minus (x,w) = -q u plus (x,-w) := by
  refine PiLp.ext fun i => ?_
  rw [PiLp.neg_apply,Inversion.q_entry,Inversion.q_entry,p,p,Optical.NormalData.signed_plus,
    Optical.NormalData.signed_minus,Dx,Dx]
  exact DFunLike.congr_fun (fderiv_fun_neg (𝕜 := ℝ) (f := fun y => u (y,-w))) (axis i)

theorem derivative_minus (u : Seed) (x : Space) (w : Sphere) :
    derivative u minus x w = -derivative u plus x (-w) := by
  have he : (fun y => q u minus (y,w)) = fun y => -q u plus (y,-w) :=
    funext fun y => q_minus u y w
  refine PiLp.ext fun i => ?_
  simp only [derivative,dq,WithLp.ofLp_toLp,he,fderiv_fun_neg,_root_.neg_apply,PiLp.neg_apply]

variable (D : Inversion.Data g h u (3/2))
include D

theorem q_plus (x : Space) (i : Fin 3) (z : Sphere) :
    q u plus (x,z) i = word (deviation u) ![i] x z + z.val i := by
  have hs : ContDiff ℝ ∞ (fun y => u (y,z)) :=
    (D.smooth.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  have he : (fun y => deviation u (y,z)) = (fun y => u (y,z)) - ⇑(innerSL ℝ z.val) :=
    funext fun _ => congrArg (_ - ·) (real_inner_comm _ _)
  rw [Inversion.q_entry,p,Optical.NormalData.signed_plus,word,he]
  simp only [List.ofFn_succ,List.ofFn_zero,Function.comp_apply,Matrix.cons_val_zero,directional,
    ((hs.differentiable (by simp) x).hasFDerivAt.sub (innerSL ℝ z.val).hasFDerivAt).fderiv,
    _root_.sub_apply,innerSL_apply_apply]
  simp [Dx,axis,EuclideanSpace.inner_single_right]

theorem derivative_plus (x : Space) (i k : Fin 3) (z : Sphere) :
    derivative u plus x z (i,k) = word (deviation u) ![i,k] x z := by
  have hs : ContDiff ℝ ∞ (fun y => q u plus (y,z)) :=
    ((Inversion.q_smooth D plus).comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  have hd := DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x
    (hs.differentiable (by simp) x).hasFDerivAt).fderiv) (axis i)
  change fderiv ℝ (fun y => q u plus (y,z) k) x (axis i) = _ at hd
  refine hd.symm.trans ?_
  rw [show (fun y => q u plus (y,z) k) = fun y => word (deviation u) ![k] y z + z.val k
    from funext fun y => q_plus D y k z,fderiv_add_const]
  simp only [word,List.ofFn_succ,List.ofFn_zero,Function.comp_apply,Matrix.cons_val_zero,
    directional]
  rfl

end Curvature.Initial.SelectedPerturbation
