import Curvature.Initial.CapArea.Density
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# One bound for the coordinate velocities and accelerations

In Definition 59.1 (`st:initial-coercivity:setting`), write each
chordal chart as a fixed smooth function into ℝ × ℝ² followed by
a constant linear map of norm at most two. Compactness is used
before the centre or its orthonormal frame is chosen.
-/

open Filter Metric Set
open scoped Real RealInnerProductSpace ContDiff Topology
noncomputable section

namespace Curvature.Initial.Coercivity
open Angular (Sphere Space)
open CapArea (Frame Plane disk lift scale)
open Sobolev (axis)

def smallDisk := closedBall (0:Plane) (π/2)

theorem disk_subset : smallDisk ⊆ disk :=
  closedBall_subset_ball (by linarith [Real.pi_lt_four] : π/2 < 2)

private def profile (v : Plane) : ℝ × Plane := (1-‖v‖^2/2,scale v • v)

private theorem profile_smooth : ContDiffOn ℝ ∞ profile disk := by
  have h : ContDiff ℝ ∞ (fun v : Plane => ‖v‖ ^ 2) := contDiff_id.norm_sq ℝ
  exact (contDiffOn_const.sub (h.contDiffOn.div_const _)).prodMk
    (((contDiffOn_const.sub (h.contDiffOn.div_const _)).sqrt
      (fun _ hv => (CapArea.radicand hv).ne')).smul contDiffOn_id)

variable {ν : Sphere} (e : Frame ν) {v : Plane}

private def place : ℝ × Plane →L[ℝ] Space :=
  (ContinuousLinearMap.fst ℝ ℝ Plane).smulRight ν.val +
    (lift e).comp (ContinuousLinearMap.snd ℝ ℝ Plane)

private theorem place_bound (p : ℝ × Plane) : ‖place e p‖ ≤ 2*‖p‖ := by
  change ‖p.1 • ν.val + lift e p.2‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_eq_of_mem_sphere,mul_one,CapArea.norm_lift,two_mul]
  exact add_le_add (norm_fst_le p) (norm_snd_le p)

private theorem profile_eq : CapArea.image e = place e ∘ profile := by
  funext y
  change _ = (1-‖y‖^2/2) • ν.val + lift e (scale y • y)
  rw [map_smul]
  rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def velocity (Y : Plane → V) (a : Plane) (y : Plane) := fderiv ℝ Y y a

theorem velocity_smooth {Y : Plane → V} (h : ContDiffOn ℝ ∞ Y disk) (a : Plane) :
    ContDiffOn ℝ ∞ (velocity Y a) disk :=
  (h.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem placed (hv : v ∈ disk) (a : Plane) :
    velocity (CapArea.image e) a v = place e (velocity profile a v) := by
  rw [velocity,profile_eq]
  have hd := (profile_smooth.contDiffAt (isOpen_ball.mem_nhds hv)).differentiableAt (by simp)
  exact DFunLike.congr_fun ((place e).hasFDerivAt.comp v hd.hasFDerivAt).fderiv a

private theorem placed_second (hv : v ∈ disk) (a b : Plane) :
    velocity (velocity (CapArea.image e) b) a v =
      place e (velocity (velocity profile b) a v) := by
  have he : velocity (CapArea.image e) b =ᶠ[𝓝 v] place e ∘ velocity profile b :=
    (isOpen_ball.eventually_mem hv).mono fun _ hy => placed e hy b
  rw [velocity,he.fderiv_eq]
  have hd := ((velocity_smooth profile_smooth b).contDiffAt
    (isOpen_ball.mem_nhds hv)).differentiableAt (by simp)
  exact DFunLike.congr_fun ((place e).hasFDerivAt.comp v hd.hasFDerivAt).fderiv a

theorem velocities : ∃ L : ℝ, 1 ≤ L ∧ ∀ {w : Sphere} (b : Frame w) (y : Plane), y ∈ smallDisk →
    (∀ i : Fin 2, ‖velocity (CapArea.image b) (axis i) y‖ ≤ L) ∧
    ∀ i j : Fin 2, ‖velocity (velocity (CapArea.image b) (axis j)) (axis i) y‖ ≤ L := by
  let k := fun (y : Plane) => ∑ i : Fin 2,
    (‖velocity profile (axis i) y‖ + ∑ j : Fin 2, ‖velocity (velocity profile (axis i)) (axis j) y‖)
  have hc : ContinuousOn k smallDisk :=
    continuousOn_finsetSum _ fun i _ =>
      ((velocity_smooth profile_smooth (axis i)).continuousOn.mono disk_subset).norm.add
        (continuousOn_finsetSum _ fun j _ => ((velocity_smooth
          (velocity_smooth profile_smooth (axis i)) (axis j)).continuousOn.mono disk_subset).norm)
  obtain ⟨B,hB⟩ := (show IsCompact smallDisk from isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  refine ⟨max 1 (2*B),le_max_left _ _,fun b y hy => ?_⟩
  have he (i : Fin 2) : ‖velocity profile (axis i) y‖ +
      ∑ j : Fin 2, ‖velocity (velocity profile (axis i)) (axis j) y‖ ≤ B := by
    refine le_trans ?_ ((Real.le_norm_self (k y)).trans (hB y hy))
    exact Finset.single_le_sum (f := fun i : Fin 2 => ‖velocity profile (axis i) y‖ +
      ∑ j : Fin 2, ‖velocity (velocity profile (axis i)) (axis j) y‖)
      (fun _ _ => by positivity) (Finset.mem_univ _)
  constructor
  · intro i
    rw [placed b (disk_subset hy)]
    exact (place_bound _ _).trans ((mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (by positivity)).trans (he i)) zero_le_two).trans (le_max_right _ _))
  · intro i j
    rw [placed_second b (disk_subset hy)]
    refine (place_bound _ _).trans ((mul_le_mul_of_nonneg_left ?_ zero_le_two).trans (le_max_right _ _))
    exact le_trans (Finset.single_le_sum
      (f := fun i => ‖velocity (velocity profile (axis j)) (axis i) y‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (he j))

theorem derivative_center (a : Plane) : fderiv ℝ (CapArea.image e) 0 a = ∑ i, a i • (e i).val :=
  (CapArea.derivative_zero e a).trans (CapArea.lift_eq e a)

end Curvature.Initial.Coercivity
