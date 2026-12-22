import Curvature.Initial.CapIncrements.Chain

/-!
# Calculus of uniformly bounded partials

Work locally at each point, so all rules apply also to functions
defined by a branch on a neighbourhood of the closed disk.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped Real RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.CapIncrements
open Angular (Sphere Space planeAt)
open CapArea (Frame Plane disk chart frame)
open Coercivity (velocity size smallDisk)
open Sobolev (axis)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {R C D : ℝ} {u v : Plane → 𝕜} {z : Plane}

structure FirstAt (C : ℝ) (u : Plane → 𝕜) (z : Plane) : Prop where
  smooth : ContDiffAt ℝ ∞ u z
  value : ‖u z‖ ≤ C
  first : ∀ i : Fin 2, ‖velocity u (axis i) z‖ ≤ C

theorem at_iff : Bound R C u ↔ ∀ z ∈ closedBall (0:Plane) R,
    FirstAt C u z ∧ ∀ j : Fin 2, FirstAt C (velocity u (axis j)) z := by
  constructor
  · intro h z hz
    exact ⟨⟨h.smooth z hz,h.value z hz,h.first z hz⟩,fun j =>
      ⟨smooth_velocity (h.smooth z hz) _,h.first z hz j,fun i => h.second z hz i j⟩⟩
  intro h
  exact ⟨fun z hz => (h z hz).1.smooth,fun z hz => (h z hz).1.value,
    fun z hz => (h z hz).1.first,fun z hz i j => ((h z hz).2 j).first i⟩

theorem differentiable_near (h : ContDiffAt ℝ ∞ u z) :
    ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ u y :=
  ((h.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)).mono fun _ hy =>
    hy.differentiableAt one_ne_zero

theorem velocity_add (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) (w : Plane) :
    velocity (fun y => u y + v y) w z = velocity u w z + velocity v w z :=
  DFunLike.congr_fun (hu.hasFDerivAt.add hv.hasFDerivAt).fderiv w

theorem velocity_mul (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) (w : Plane) :
    velocity (fun y => u y * v y) w z =
      u z * velocity v w z + v z * velocity u w z :=
  DFunLike.congr_fun (hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv w

namespace FirstAt

theorem congr (hu : FirstAt C u z) (he : v =ᶠ[𝓝 z] u) : FirstAt C v z := by
  refine ⟨hu.smooth.congr_of_eventuallyEq he,he.eq_of_nhds.symm ▸ hu.value,?_⟩
  intro i
  rw [velocity,he.fderiv_eq]
  exact hu.first i

theorem mono (hu : FirstAt C u z) (h : C ≤ D) : FirstAt D u z :=
  ⟨hu.smooth,hu.value.trans h,fun i => (hu.first i).trans h⟩

theorem nonneg (hu : FirstAt C u z) : 0 ≤ C := (norm_nonneg _).trans hu.value

theorem diff (hu : FirstAt C u z) : DifferentiableAt ℝ u z := hu.smooth.differentiableAt (by simp)

theorem const {c : 𝕜} (hc : ‖c‖ ≤ C) : FirstAt C (fun _ => c) z := by
  refine ⟨contDiffAt_const,hc,fun i => ?_⟩
  rw [velocity,fderiv_const_apply,zero_apply,norm_zero]
  exact (norm_nonneg _).trans hc

theorem add (hu : FirstAt C u z) (hv : FirstAt D v z) :
    FirstAt (C+D) (fun y => u y + v y) z := by
  refine ⟨hu.smooth.add hv.smooth,(norm_add_le ..).trans (add_le_add hu.value hv.value),?_⟩
  intro i
  rw [velocity_add hu.diff hv.diff]
  exact (norm_add_le ..).trans (add_le_add (hu.first i) (hv.first i))

theorem mul (hu : FirstAt C u z) (hv : FirstAt D v z) :
    FirstAt (C*D+C*D) (fun y => u y * v y) z := by
  have hp := mul_nonneg hu.nonneg hv.nonneg
  refine ⟨hu.smooth.mul hv.smooth,?_,?_⟩
  · rw [norm_mul]
    exact (mul_le_mul hu.value hv.value (norm_nonneg _) hu.nonneg).trans (le_add_of_nonneg_right hp)
  intro i
  rw [velocity_mul hu.diff hv.diff]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul hu.value (hv.first i) (norm_nonneg _) hu.nonneg
  rw [norm_mul,mul_comm]
  exact mul_le_mul (hu.first i) hv.value (norm_nonneg _) hu.nonneg

end FirstAt

namespace Bound

theorem congr (hu : Bound R C u) (he : ∀ z ∈ closedBall (0:Plane) R, v =ᶠ[𝓝 z] u) :
    Bound R C v := by
  apply at_iff.mpr
  intro z hz
  obtain ⟨ht,hd⟩ := at_iff.mp hu z hz
  refine ⟨ht.congr (he z hz),fun i => (hd i).congr ?_⟩
  exact ((he z hz).fderiv (𝕜 := ℝ)).mono fun y hy => DFunLike.congr_fun hy _

theorem mono (hu : Bound R C u) (h : C ≤ D) : Bound R D u := by
  refine at_iff.mpr fun z hz => ?_
  obtain ⟨ht,hd⟩ := at_iff.mp hu z hz
  exact ⟨ht.mono h,fun i => (hd i).mono h⟩

theorem const {c : 𝕜} (hc : ‖c‖ ≤ C) : Bound R C (fun _ => c) := by
  refine at_iff.mpr fun z _ => ⟨FirstAt.const hc,fun j => ?_⟩
  have he : velocity (fun _ : Plane => c) (axis j) = fun _ => 0 := by
    funext y
    rw [velocity,fderiv_const_apply,zero_apply]
  rw [he]
  exact FirstAt.const (by rw [norm_zero]; exact (norm_nonneg _).trans hc)

theorem add (hu : Bound R C u) (hv : Bound R D v) :
    Bound R (C+D) (fun y => u y + v y) := by
  refine at_iff.mpr fun z hz => ?_
  obtain ⟨ht,hd⟩ := at_iff.mp hu z hz
  obtain ⟨hs,hf⟩ := at_iff.mp hv z hz
  refine ⟨ht.add hs,fun j => ((hd j).add (hf j)).congr ?_⟩
  filter_upwards [differentiable_near ht.smooth,differentiable_near hs.smooth] with y hy hy'
  exact velocity_add hy hy' _

theorem mul (hu : Bound R C u) (hv : Bound R D v) :
    Bound R (4*C*D) (fun y => u y * v y) := by
  refine at_iff.mpr fun z hz => ?_
  obtain ⟨ht,hd⟩ := at_iff.mp hu z hz
  obtain ⟨hs,hf⟩ := at_iff.mp hv z hz
  have hp := mul_nonneg ht.nonneg hs.nonneg
  refine ⟨(ht.mul hs).mono (by linarith),fun j => ?_⟩
  refine (((ht.mul (hf j)).add (hs.mul (hd j))).mono (by linarith : _ ≤ 4*C*D)).congr ?_
  filter_upwards [differentiable_near ht.smooth,differentiable_near hs.smooth] with y hy hy'
  exact velocity_mul hy hy' _

theorem ofReal {f : Plane → ℝ} (hf : Bound R C f) : Bound R C (fun z => (f z : ℂ)) :=
  hf.compose Complex.ofRealCLM (fun x => le_of_eq (Complex.norm_real x))

end Bound
end Curvature.Initial.CapIncrements
