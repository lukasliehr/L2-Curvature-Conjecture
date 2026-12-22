import Curvature.Initial.NarrowCap.Phase

/-!
# Uniform Taylor estimates in the centre coordinates

The second derivative bound in `st:initial-coercivity:narrow-cap`
is independent of the chosen tangent frame. The gradient and
value estimates follow by the mean value inequality on two
nested, convex disks.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.NarrowCap
open Angular (Sphere Space planeAt)
open CapArea (Frame Plane disk chart lift)
open Coercivity (velocity gradient size smallDisk)
open Inversion (Seed)
open Bounds (Φ)
open Sobolev (axis)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {ν : Sphere} (b : Frame ν) {p : Seed} (hp : Smooth p)
    {x : Space} {C : ℝ} {y : Plane}

private theorem first_sub {f : Plane → ℝ} {g : Plane → Space} (L : Space →L[ℝ] ℝ)
    (hf : ContDiffOn ℝ ∞ f disk) (hg : ContDiffOn ℝ ∞ g disk) (hy : y ∈ disk) (v : Plane) :
    velocity (f - L ∘ g) v y = velocity f v y - L (velocity g v y) := by
  have ha := (hf.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
  have hc := (hg.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
  rw [velocity,fderiv_sub ha (L.differentiableAt.comp _ hc),
    (L.hasFDerivAt.comp _ hc.hasFDerivAt).fderiv]
  rfl

include hp in
theorem second_formula (d : Space) (hy : y ∈ disk) (u v : Plane) :
    velocity (velocity (residual b p x) v) u y =
      velocity (velocity (subtract p x d ∘ chart b) v) u y -
      ⟪Φ p ν x - d,velocity (velocity (CapArea.image b) v) u y⟫ := by
  let L := innerSL ℝ (Φ p ν x - d)
  let f := subtract p x d ∘ chart b
  let g := CapArea.image b
  have hf : ContDiffOn ℝ ∞ f disk :=
    contMDiffOn_iff_contDiffOn.mp ((sub_smooth hp x d).comp_contMDiffOn (CapArea.chart_smooth b))
  have hg := CapArea.smooth_image b
  have he {t : Plane} (ht : t ∈ disk) : residual b p x =ᶠ[𝓝 t] f - L ∘ g :=
    (isOpen_ball.eventually_mem ht).mono fun z hz => affine_eq b p x d z hz
  have he' : velocity (residual b p x) v =ᶠ[𝓝 y] velocity f v - L ∘ velocity g v := by
    filter_upwards [isOpen_ball.eventually_mem hy] with t ht
    rw [velocity,(he ht).fderiv_eq]
    exact first_sub L hf hg ht v
  rw [velocity,he'.fderiv_eq]
  exact first_sub L (Coercivity.velocity_smooth hf v) (Coercivity.velocity_smooth hg v) hy u

theorem uniform_second :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {ν : Sphere} (b : Frame ν) {p : Seed}, Smooth p →
      ∀ {x : Space} {C : ℝ}, 0 ≤ C → AffineBound p x C → ∀ y ∈ smallDisk,
      ∀ i j : Fin 2, |velocity (velocity (residual b p x) (axis j)) (axis i) y| ≤ K*C := by
  obtain ⟨L,hL,h₁⟩ := Coercivity.coordinate_bounds
  obtain ⟨D,hD,h₂⟩ := Coercivity.velocities
  refine ⟨2*L + 2*D,by linarith,?_⟩
  intro ν b p hp x C hc h y hy i j
  obtain ⟨d,hd⟩ := h
  have hq := (sub_smooth hp x d).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  rw [second_formula b hp d (Coercivity.disk_subset hy)]
  refine (abs_sub ..).trans ?_
  have h₃ := (h₁ b _ hq y hy).2 i j
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add (hd (chart b y) 1 (by decide))
    (hd (chart b y) 2 (by decide))) (zero_le_one.trans hL)
  have h₅ := mul_le_mul (center_sub b hp hd) ((h₂ b y hy).2 i j)
    (norm_nonneg _) (by positivity)
  exact (add_le_add (h₃.trans h₄) ((abs_real_inner_le_norm ..).trans h₅)).trans_eq (by ring)

def secondCost := uniform_second.choose

theorem secondCost_one : 1 ≤ secondCost := uniform_second.choose_spec.1

theorem secondCost_pos : 0 < secondCost := zero_lt_one.trans_le secondCost_one

theorem from_axes (L : Plane →L[ℝ] ℝ) {M : ℝ} (hm : 0 ≤ M)
    (he : ∀ i : Fin 2, |L (axis i)| ≤ M) : ‖L‖ ≤ 2*M := by
  refine L.opNorm_le_bound (by positivity) fun u => ?_
  conv_lhs => rw [← Sobolev.sum_coord_axis u,map_sum]
  refine (norm_sum_le ..).trans ?_
  simp only [map_smul,norm_smul,Real.norm_eq_abs]
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul (PiLp.norm_apply_le u i) (he i) (abs_nonneg _) (norm_nonneg _)).trans_eq
    (by simp; ring)

variable (hc : 0 ≤ C) (h : AffineBound p x C)
include hp hc h

theorem first_estimate (hy : y ∈ smallDisk) (j : Fin 2) :
    |velocity (residual b p x) (axis j) y| ≤ 2 * (secondCost*C) * ‖y‖ := by
  let f := velocity (residual b p x) (axis j)
  have hd (z) (hz : z ∈ smallDisk) : DifferentiableAt ℝ f z :=
    ((Coercivity.velocity_smooth (smooth_residual b hp x) (axis j)).contDiffAt
      (isOpen_ball.mem_nhds (Coercivity.disk_subset hz))).differentiableAt (by simp)
  have hm (z) (hz : z ∈ smallDisk) : ‖fderiv ℝ f z‖ ≤ 2*(secondCost*C) :=
    from_axes _ (mul_nonneg secondCost_pos.le hc)
      (fun i => uniform_second.choose_spec.2 b hp hc h z hz i j)
  have he := (convex_closedBall (0:Plane) (π/2)).norm_image_sub_le_of_norm_fderiv_le
    hd hm (mem_closedBall_self (by positivity)) hy
  simpa only [f,first_zero b hp,sub_zero,Real.norm_eq_abs] using he

theorem value_estimate (hy : y ∈ smallDisk) :
    |residual b p x y| ≤ 4 * (secondCost*C) * ‖y‖^2 := by
  let f := residual b p x
  have hs : closedBall (0:Plane) ‖y‖ ⊆ smallDisk :=
    closedBall_subset_closedBall (mem_closedBall_zero_iff.mp hy)
  have hd (z) (hz : z ∈ closedBall (0:Plane) ‖y‖) : DifferentiableAt ℝ f z :=
    ((smooth_residual b hp x).contDiffAt
      (isOpen_ball.mem_nhds (Coercivity.disk_subset (hs hz)))).differentiableAt (by simp)
  have hm (z) (hz : z ∈ closedBall (0:Plane) ‖y‖) :
      ‖fderiv ℝ f z‖ ≤ 2 * (2 * (secondCost*C) * ‖y‖) :=
    from_axes _ (by have := secondCost_pos; positivity) (fun i =>
      (first_estimate b hp hc h (hs hz) i).trans (mul_le_mul_of_nonneg_left
        (mem_closedBall_zero_iff.mp hz) (by have := secondCost_pos; positivity)))
  have he := (convex_closedBall (0:Plane) ‖y‖).norm_image_sub_le_of_norm_fderiv_le
    hd hm (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.mpr le_rfl)
  simp only [f,residual_zero,sub_zero,Real.norm_eq_abs] at he
  exact he.trans_eq (by ring)

end Curvature.Initial.NarrowCap
