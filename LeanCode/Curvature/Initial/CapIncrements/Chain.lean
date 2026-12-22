import Curvature.Initial.CapIncrements.Basic

/-!
# Affine changes of cap coordinates

The derivative formulas here are local at a point of the closed
disk. They only use differentiability in an ambient neighbourhood.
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

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Plane → E} {h : ℝ} {z : Plane}

theorem smooth_velocity (hu : ContDiffAt ℝ ∞ u z) (v : Plane) :
    ContDiffAt ℝ ∞ (velocity u v) z :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem affine_first (hu : DifferentiableAt ℝ u (h • z))
    (L : E →L[ℝ] F) (c : F) (v : Plane) :
    velocity (fun y => L (u (h • y)) + c) v z = h • L (velocity u v (h • z)) := by
  have hd := hu.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul h)
  refine (DFunLike.congr_fun ((L.hasFDerivAt.comp _ hd).add_const c).fderiv v).trans ?_
  simp [ContinuousLinearMap.comp_apply,velocity]

theorem affine_second (hu : ContDiffAt ℝ ∞ u (h • z))
    (L : E →L[ℝ] F) (c : F) (v w : Plane) :
    velocity (velocity (fun y => L (u (h • y)) + c) w) v z =
      h^2 • L (velocity (velocity u w) v (h • z)) := by
  have he : velocity (fun y => L (u (h • y)) + c) w =ᶠ[𝓝 z]
      fun y => (h • L) (velocity u w (h • y)) + 0 := by
    have hh := (hu.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)
    filter_upwards [((continuous_id.const_smul h).continuousAt (x := z)).eventually hh] with y hy
    rw [add_zero]
    exact affine_first (hy.differentiableAt one_ne_zero) L c w
  rw [velocity,he.fderiv_eq]
  exact (affine_first ((smooth_velocity hu w).differentiableAt (by simp)) (h • L) 0 v).trans
    (by rw [smul_apply,smul_smul,sq])

theorem composition_first (hu : ContDiffAt ℝ ∞ u z)
    (L : E →L[ℝ] F) (v : Plane) :
    velocity (L ∘ u) v z = L (velocity u v z) := by
  simpa only [one_smul,add_zero,Function.comp_def] using!
    affine_first (u := u) (h := 1) (z := z)
      (by rw [one_smul]; exact hu.differentiableAt (by simp)) L 0 v

theorem composition_second (hu : ContDiffAt ℝ ∞ u z)
    (L : E →L[ℝ] F) (v w : Plane) :
    velocity (velocity (L ∘ u) w) v z = L (velocity (velocity u w) v z) := by
  simpa only [one_smul,add_zero,one_pow,Function.comp_def] using!
    affine_second (u := u) (h := 1) (z := z) (by rwa [one_smul]) L 0 v w

theorem Bound.compose {R C : ℝ} (hu : Bound R C u) (L : E →L[ℝ] F)
    (hL : ∀ a, ‖L a‖ ≤ ‖a‖) : Bound R C (L ∘ u) := by
  refine ⟨fun z hz => L.contDiff.contDiffAt.comp z (hu.smooth z hz),
    fun z hz => (hL _).trans (hu.value z hz),?_,?_⟩
  · intro z hz i
    rw [composition_first (hu.smooth z hz)]
    exact (hL _).trans (hu.first z hz i)
  intro z hz i j
  rw [composition_second (hu.smooth z hz)]
  exact (hL _).trans (hu.second z hz i j)

theorem Bound.component {R C : ℝ} {u : Plane → Space} (hu : Bound R C u) (i : Fin 3) :
    Bound R C (fun z => u z i) :=
  hu.compose (EuclideanSpace.proj i) (fun a => PiLp.norm_apply_le a i)

theorem norm_coord {M : ℝ} {v : Space} (hv : ∀ i, |v i| ≤ M) : ‖v‖ ≤ 3*M := by
  rw [← Sobolev.sum_coord_axis v]
  refine (norm_sum_le ..).trans ?_
  simp only [norm_smul,Sobolev.norm_axis,mul_one,Real.norm_eq_abs]
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => hv i).trans_eq (by simp)

theorem op_norm (L : Plane →L[ℝ] E) {M : ℝ} (hm : 0 ≤ M)
    (he : ∀ i : Fin 2, ‖L (axis i)‖ ≤ M) : ‖L‖ ≤ 2*M := by
  refine L.opNorm_le_bound (by positivity) fun u => ?_
  conv_lhs => rw [← Sobolev.sum_coord_axis u,map_sum]
  refine (norm_sum_le ..).trans ?_
  simp only [map_smul,norm_smul]
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul (PiLp.norm_apply_le u i) (he i) (norm_nonneg _) (norm_nonneg _)).trans_eq
    (by simp; ring)

end Curvature.Initial.CapIncrements
