import Curvature.Initial.Cap.Outer.Input
import Curvature.Initial.Cap.Outer.Domain

/-!
# State of the physical or auxiliary field

For `st:fd096-3:outer-integrals` use the error relative to the affine
phase to form the two lists of spatial derivatives. The identities
for p, Dp and DG verify that these are the Cartesian derivatives of
the supplied phase and metric, without a change of fields.
-/

open Filter Set Manifold
open scoped Matrix.Norms.Frobenius ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Cap.Outer
open Angular (Sphere)
open Inversion (Seed)
open Parabolic.Graph (Field)
open Sobolev (classicalGradient directional axis)
open RicciCoordinates (Mat grad)
open Coercivity (radial radial_unit)

def model (M : Mat 3) (z : Pair) : State := State.constant M (omegaVec z)

def change (G k : Field) (u : Seed) (M : Mat 3) (z : Pair) : State :=
  ((G z.1 - M,WithLp.toLp 2 fun i => directional [horizontal i] (error u) z),
    grad G z.1,(fun i j => directional [horizontal i,horizontal j] (error u) z),k z.1)

def state (G k : Field) (u : Seed) (z : Pair) : State :=
  ((G z.1,omegaVec z + WithLp.toLp 2 fun i => directional [horizontal i] (error u) z),
    grad G z.1,(fun i j => directional [horizontal i,horizontal j] (error u) z),k z.1)

theorem state_change (G k : Field) (u : Seed) (M : Mat 3) :
    (fun z => state G k u z - model M z) = change G k u M := by
  funext z
  simp [state,model,State.constant,change]

theorem model_smooth (M : Mat 3) : ContDiffOn ℝ ∞ (model M) Ω :=
  (contDiffOn_const.prodMk smooth_omega).prodMk contDiffOn_const

theorem model_mem {M : Mat 3} (hM : M ∈ admissible) (z : Pair) : model M z ∈ State.U :=
  State.mem_U (admissible_pos hM) (ne_zero_of_mem_unit_sphere (radial z.2))

variable {G k : Field} {u : Seed} {D η : ℝ} (h : Phase D η u)

theorem grad_smooth (hg : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (grad G) :=
  contDiff_pi.mpr fun _ => (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

include h in
theorem state_smooth (hg : ContDiff ℝ ∞ G) (hk : ContDiff ℝ ∞ k) :
    ContDiffOn ℝ ∞ (state G k u) Ω :=
  ((hg.comp contDiff_fst).contDiffOn.prodMk (smooth_omega.add
    ((contDiffOn_piLp 2).mpr fun i => smooth h.smooth_error [horizontal i]))).prodMk
    (((grad_smooth hg).comp contDiff_fst).contDiffOn.prodMk
      ((contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
        smooth h.smooth_error [horizontal i,horizontal j]).prodMk (hk.comp contDiff_fst).contDiffOn))

theorem flat_first (w : Sphere) (i : I) (x : X) :
    fderiv ℝ (fun y => ⟪y,w.val⟫) x (axis i) = w.val i := by
  have he : (fun y => ⟪y,w.val⟫) = innerSL ℝ w.val := funext fun _ => real_inner_comm _ _
  rw [he,(innerSL ℝ w.val).fderiv]
  simp [axis,EuclideanSpace.inner_single_right]

namespace Phase
include h

theorem spatial (x : X) (w : Sphere) :
    DifferentiableAt ℝ (fun y => u (y,w)) x :=
  ((h.smooth.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)) x

theorem error_first (w : Sphere) (x : X) (i : I) :
    directional [axis i] (fun y => error u (y,w.val)) x =
      fderiv ℝ (fun y => u (y,w)) x (axis i) - w.val i := by
  have he : (fun y => error u (y,w.val)) = fun y => u (y,w) - ⟪y,w.val⟫ := by
    funext y
    simp [error,lift,Bounds.deviation,Inversion.flat]
  rw [he]
  change fderiv ℝ (fun y => u (y,w) - ⟪y,w.val⟫) x (axis i) = _
  have hl : DifferentiableAt ℝ (fun y => ⟪y,w.val⟫) x :=
    (differentiableAt_id.inner ℝ (differentiableAt_const w.val))
  rw [fderiv_fun_sub (h.spatial x w) hl,_root_.sub_apply,flat_first]

theorem covector (G k : Field) (x : X) (w : Sphere) :
    State.p (state G k u (x,w.val)) = classicalGradient (fun y => u (y,w)) x := by
  apply PiLp.ext
  intro i
  have he := spatial_slice h.smooth_error [i] w x
  rw [List.map_singleton,List.map_singleton,h.error_first] at he
  change (radial w.val).val i + directional [horizontal i] (error u) (x,w.val) =
    fderiv ℝ (fun y => u (y,w)) x (axis i)
  rw [radial_unit,he]
  ring

theorem hessian (G k : Field) (x : X) (w : Sphere) (i j : I) :
    State.Dp (state G k u (x,w.val)) i j =
      directional [axis i,axis j] (fun y => u (y,w)) x := by
  refine (spatial_slice h.smooth_error [i,j] w x).trans ?_
  change fderiv ℝ (directional [axis j] (fun y => error u (y,w.val))) x (axis i) = _
  rw [funext (fun y => h.error_first w y j),fderiv_sub_const]
  rfl

theorem state_segment {M : Mat 3} (hG : ∀ x, G x ∈ admissible) (hM : M ∈ admissible)
    (k : Field) (x : X) (w : Sphere) :
    segment ℝ (state G k u (x,w.val)) (model M (x,w.val)) ⊆ State.K := by
  refine State.segment_in (w := w) (hG x) hM ?_ ?_
  · rw [h.covector]
    exact h.close x w
  exact congrArg Subtype.val (radial_unit w)

theorem state_radial (G k : Field) {z : Pair} (hz : z ∈ Ω) :
    state G k u z = state G k u (z.1,(radial z.2).val) := by
  have he (l : List I) : directional (l.map horizontal) (error u) z =
      directional (l.map horizontal) (error u) (z.1,(radial z.2).val) := by
    refine (spatial_slice_at h.smooth_error l z.2 hz z.1).trans ?_
    rw [spatial_slice h.smooth_error l (radial z.2)]
    simp only [error,lift,radial_unit]
  have h₁ (i : I) := he [i]
  have h₂ (i j : I) := he [i,j]
  simp only [List.map_cons,List.map_nil] at h₁ h₂
  simp only [state,omegaVec,h₁,h₂,radial_unit]

theorem state_mem (hG : ∀ x, G x ∈ admissible) (k : Field) :
    MapsTo (state G k u) Ω State.U := by
  intro z hz
  rw [h.state_radial G k hz]
  exact State.subset_U (h.state_segment hG admissible_one k _ _ (left_mem_segment ℝ _ _))

theorem smooth_output (hG : ∀ x, G x ∈ admissible) (hg : ContDiff ℝ ∞ G) (hk : ContDiff ℝ ∞ k) :
    ContDiffOn ℝ ∞ (State.output ∘ state G k u) Ω :=
  State.smooth_output.comp (state_smooth h hg hk) (h.state_mem hG k)

end Phase
end Curvature.Initial.Cap.Outer
