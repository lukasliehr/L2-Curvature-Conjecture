import Curvature.Parabolic.Interior.Calculus
import Curvature.Parabolic.Interior.Elliptic
import Curvature.Parabolic.Continuation.Barrier.AtMaximum

/-!
# Testing a maximum on a closed backward cylinder

The point may lie on the top face. The left time derivative
then has the required sign. In space the maximum is local,
so no extension across the lateral boundary is necessary.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Interior

open Graph (Plane)
open Sobolev (axis)

variable {z x : Event} {R : ℝ} {U : Set Event} {f : Event → ℝ}
    {A : Event → RicciCoordinates.Mat 2}

theorem maximum (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hs : Q z R ⊆ U) (hx : x ∈ Q z R) (ht : z.1-R^2 < x.1) (hy : x.2 ∈ ball z.2 R)
    (hm : ∀ y ∈ Q z R, f y ≤ f x) (ha : Elliptic (A x)) (V : Event → Plane) :
    0 ≤ L A V f x := by
  have hc := hf.contDiffAt (ho.mem_nhds (hs hx))
  have hd := hc.differentiableAt (by simp)
  have he : HasDerivAt (fun s => f (s,x.2)) (dt f x) x.1 :=
    hd.hasFDerivAt.comp_hasDerivAt x.1
      ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))
  have h₁ := Continuation.Barrier.time_test ht hx.1.2 he.hasDerivWithinAt
    (fun s h => hm (s,x.2) ⟨h,hx.2⟩)
  let u := fun y => f (x.1,y)
  have hu : ContDiffAt ℝ 2 u x.2 :=
    (hc.comp x.2 (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hu' : IsLocalMax u x.2 := by
    filter_upwards [isOpen_ball.mem_nhds hy] with y h
    exact hm (x.1,y) ⟨hx.1,ball_subset_closedBall h⟩
  have hz (i) : D f x i = 0 := Continuation.Maximum.first_zero hu' i
  have hh (i j) : D (D f) x i j = Continuation.Maximum.second u x.2 i j := by
    have hh := ((D_smooth ho hf).contDiffAt (ho.mem_nhds (hs hx))).differentiableAt (by simp)
    rw [← DD_column hh,Continuation.Maximum.second_eq hu]
    rfl
  have h₂ := Continuation.Maximum.contraction hu hu' ha.semidefinite
  simp only [L,hz,hh,smul_eq_mul,mul_zero,Finset.sum_const_zero,sub_zero]
  exact sub_nonneg.mpr (h₂.trans h₁)

theorem L_scale (A : Event → RicciCoordinates.Mat 2) (V : Event → Plane)
    (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) (a : ℝ) :
    L A V (fun y => a * f y) x = a * L A V f x := by
  rw [L_mul A V ho contDiffOn_const hf hx,L_const,D_const]
  simp

end Curvature.Parabolic.Interior
