import Curvature.Optical.NormalRays.Antipodal
import Curvature.Optical.PreparedInitial.Spatial
import Curvature.Initial.SignedChart.Sign

/-!
# Hamilton trajectories of the signed normal seed

Definition `st:fd031-1:normal-rays`. All labels and times use one
jointly smooth family, including both caps. The spatial derivatives
keep the time and angular label fixed.
-/

open Filter Module Set Manifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.NormalData

open Angular (Sphere Space)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 550000

local notation "M" => ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2)

abbrev VectorFamily := ℝ × Space × Sphere → Space

variable {B : NormalBounds} (D : NormalData B) (σ : Sign)

def initialMomentum (z : Space × Sphere) := column (Dx (signed D.a σ) z.2 z.1)

theorem initialMomentum_smooth : ContMDiff M 𝓘(ℝ,Space) ∞ (D.initialMomentum σ) :=
  (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contMDiff.comp
    (PreparedInitial.spatial (Initial.SignedChart.smooth D.smooth_a σ))

theorem Dx_minus (a : Seed) (w : Sphere) (x : Space) :
    Dx (signed a minus) w x = -Dx a (-w) x := by
  rw [signed_minus,Dx,Dx]
  exact fderiv_fun_neg

theorem Dxx_minus (a : Seed) (w : Sphere) (x : Space) :
    Dxx (signed a minus) w x = -Dxx a (-w) x := by
  rw [Dxx,Dxx,show Dx (signed a minus) w = -Dx a (-w) from funext (Dx_minus a w),fderiv_neg]

theorem initialMomentum_bound (x : Space) (w : Sphere) :
    ‖D.initialMomentum σ (x,w)‖ ∈ Icc B.c₀ B.C₀ := by
  rw [initialMomentum,column_norm]
  rcases signs σ with rfl|rfl
  · rw [signed_plus]; exact D.gradient w x
  rw [Dx_minus,norm_neg]
  exact D.gradient (-w) x

theorem initialMomentum_ne (x : Space) (w : Sphere) : D.initialMomentum σ (x,w) ≠ 0 :=
  norm_pos_iff.mp (B.initial_pos.trans_le (D.initialMomentum_bound σ x w).1)

theorem signed_hessian (x : Space) (w : Sphere) : ‖Dxx (signed D.a σ) w x‖ ≤ B.K₀ := by
  rcases signs σ with rfl|rfl
  · rw [signed_plus]; exact D.hessian w x
  rw [Dxx_minus]
  exact (norm_neg (Dxx D.a (-w) x)).trans_le (D.hessian (-w) x)

structure Rays where
  F : VectorFamily
  P : VectorFamily
  smoothF : Slab.SmoothParam Model (Icc 0 B.L) F
  smoothP : Slab.SmoothParam Model (Icc 0 B.L) P
  nonzero : ∀ t ∈ Icc 0 B.L, ∀ y w, P (t,y,w) ≠ 0
  initialF : ∀ y w, F (0,y,w) = y
  initialP : ∀ y w, P (0,y,w) = D.initialMomentum σ (y,w)
  position : ∀ t ∈ Icc 0 B.L, ∀ y w, HasDerivWithinAt (fun r => F (r,y,w))
    (-D.Hp σ t (F (t,y,w)) (P (t,y,w))) (Icc 0 B.L) t
  momentum : ∀ t ∈ Icc 0 B.L, ∀ y w, HasDerivWithinAt (fun r => P (r,y,w))
    (D.Hx σ t (F (t,y,w)) (P (t,y,w))) (Icc 0 B.L) t

namespace Rays

variable {D σ} (R : D.Rays σ)

def J (t : ℝ) (y : Space) (w : Sphere) : Space →L[ℝ] Space :=
  fderiv ℝ (fun x => R.F (t,x,w)) y

def K (t : ℝ) (y : Space) (w : Sphere) : Space →L[ℝ] Space :=
  fderiv ℝ (fun x => R.P (t,x,w)) y

theorem J_zero (y : Space) (w : Sphere) : R.J 0 y w = ContinuousLinearMap.id ℝ Space := by
  rw [J,show (fun x => R.F (0,x,w)) = id from funext fun _ => R.initialF _ _,fderiv_id]

theorem K_zero (y : Space) (w : Sphere) :
    R.K 0 y w = ((InnerProductSpace.toDual ℝ Space).symm :
      (Space →L[ℝ] ℝ) →L[ℝ] Space).comp (Dxx (signed D.a σ) w y) := by
  let T := (InnerProductSpace.toDual ℝ Space).symm
  have he : (fun x => R.P (0,x,w)) = T ∘ Dx (signed D.a σ) w :=
    funext fun _ => R.initialP _ _
  rw [K,he]
  exact T.comp_fderiv

theorem K_zero_bound (y : Space) (w : Sphere) : ‖R.K 0 y w‖ ≤ B.K₀ := by
  rw [R.K_zero,ContinuousLinearMap.opNorm_linearIsometryEquiv_comp]
  exact D.signed_hessian σ y w

end Rays
end Curvature.Optical.NormalData
