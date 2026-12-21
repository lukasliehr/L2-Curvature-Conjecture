import Curvature.SpatialCap.Cut.Transition

/-!
# Smooth fills of a closed comparison cut

For `st:a2-spatial-cap:cut`, the filling maps take values within
the actual cylinder. Relative derivatives of the original field
therefore suffice, even when the time is an endpoint.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.SpatialCap
open Bel (ChartPoint ChartSmooth)
open Harmonic (X)

variable {p : Parameters} {C : Cylinder p}

namespace Region

variable (R : Region C) {s : ℝ} {x : X}


def fillTime (s : ℝ) (n : ℕ) (x : X) :=
  s + Transition.offset n (R.h x - s)

def fillPoint (s : ℝ) (n : ℕ) (x : X) : ChartPoint := (R.fillTime s n x,x)

theorem h_smooth : ContDiffOn ℝ ∞ R.h (ball 0 p.R₂) :=
  R.smooth.mono (ball_subset_closedBall.trans R.contains)

theorem h_at (hx : x ∈ ball (0:X) p.R₂) : ContDiffAt ℝ ∞ R.h x :=
  R.h_smooth.contDiffAt (isOpen_ball.mem_nhds hx)

theorem fill_smooth (s : ℝ) (n : ℕ) : ContDiffOn ℝ ∞ (R.fillTime s n) (ball 0 p.R₂) :=
  contDiffOn_const.add ((Transition.offset_smooth n).comp_contDiffOn
    (R.h_smooth.sub contDiffOn_const))

theorem fill_window (hs : s ∈ p.window) (n : ℕ) (hx : x ∈ ball (0:X) p.R₂) :
    R.fillTime s n x ∈ p.window := by
  obtain ⟨hl,hu⟩ := Transition.offset_bounds n (R.h x - s)
  refine ⟨hs.1.trans (le_add_of_nonneg_right hl),?_⟩
  have hh := (R.heights _ (ball_subset_closedBall hx)).2
  have ht := hu.trans (max_le (by linarith [hs.2] : 0 ≤ -s) (by linarith))
  unfold fillTime
  linarith

theorem fill_maps (hs : s ∈ p.window) (n : ℕ) :
    MapsTo (R.fillPoint s n) (ball 0 p.R₂) p.K :=
  fun _ hx => ⟨p.window_subset (R.fill_window hs n hx),hx⟩

theorem fill_at (s : ℝ) (n : ℕ) (hx : x ∈ ball (0:X) p.R₂) :
    HasFDerivAt (R.fillPoint s n) (ScalarRegion.column (fderiv ℝ (R.fillTime s n) x)) x :=
  (((R.fill_smooth s n).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt.prodMk (hasFDerivAt_id _)

theorem fill_fixed (s : ℝ) (n : ℕ) (hx : x ∈ R.cut s) :
    R.fillPoint s n =ᶠ[𝓝 x] fun y => (s,y) := by
  have hc := (continuousAt_const (y := (n:ℝ)+1)).mul
    ((R.h_at hx.1.1.2).continuousAt.sub (continuousAt_const (y := s)))
  have ht : ((n:ℝ)+1)*(R.h x-s) < 1 :=
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx.1.2)).trans_lt zero_lt_one
  filter_upwards [hc.eventually (gt_mem_nhds ht)] with y hy
  dsimp only [Pi.mul_apply,Pi.sub_apply] at hy
  change (s + Transition.offset n (R.h y-s),y) = (s,y)
  rw [Transition.offset_zero hy.le,add_zero]

theorem fill_late (s : ℝ) (n : ℕ) (hx : x ∈ ball (0:X) p.R₂)
    (ht : 2 < ((n:ℝ)+1)*(R.h x-s)) :
    R.fillPoint s n =ᶠ[𝓝 x] R.graph := by
  have hc := (continuousAt_const (y := (n:ℝ)+1)).mul
    ((R.h_at hx).continuousAt.sub (continuousAt_const (y := s)))
  filter_upwards [hc.eventually (lt_mem_nhds ht)] with y hy
  dsimp only [Pi.mul_apply,Pi.sub_apply] at hy
  change (s + Transition.offset n (R.h y-s),y) = (R.h y,y)
  rw [Transition.offset_id hy.le]
  congr 1
  ring

theorem fill_slope :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : ℝ) (n : ℕ) (x : X), x ∈ ball (0:X) p.R₂ →
      ‖ScalarRegion.column (fderiv ℝ (R.fillTime s n) x)‖ ≤ B := by
  obtain ⟨K,hK,hb⟩ := Transition.bound
  refine ⟨max (K*p.Λ) 1,zero_le_one.trans (le_max_right _ _),fun s n x hx => ?_⟩
  have hh := ((R.h_at hx).differentiableAt (by simp)).hasFDerivAt.sub_const s
  have hd := (((Transition.offset_smooth n).differentiable (by simp) (R.h x - s)).hasDerivAt
    |>.comp_hasFDerivAt x hh).const_add s
  rw [ScalarRegion.column,ContinuousLinearMap.opNorm_prod,Prod.norm_def,
    show fderiv ℝ (R.fillTime s n) x = _ from hd.fderiv,norm_smul,Transition.derivative,
    ContinuousLinearMap.norm_id]
  exact max_le_max (mul_le_mul (hb _) (R.slope _ hx) (norm_nonneg _) hK) le_rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : ChartPoint → E}

def fill (s : ℝ) (n : ℕ) (z : ChartPoint → E) := z ∘ R.fillPoint s n

theorem smooth_fill (hs : s ∈ p.window) (n : ℕ) (hz : ChartSmooth p.K z) :
    ContDiffOn ℝ ∞ (R.fill s n z) (ball 0 p.R₂) :=
  hz.smoothOn.comp ((R.fill_smooth s n).prodMk contDiffOn_id) (R.fill_maps hs n)

theorem fill_bound (hs : s ∈ p.window) (hz : ChartSmooth p.K z) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (x : X), x ∈ ball (0:X) (p.R s) →
      ‖R.fill s n z x‖ ≤ K ∧ ‖fderiv ℝ (R.fill s n z) x‖ ≤ K := by
  let D := p.window ×ˢ closedBall (0:X) (p.R s)
  have hc : IsCompact D := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hr := (p.radius hs).2.trans_lt ((p.inner.trans p.outer).trans p.margin)
  have hd : D ⊆ p.K := fun _ h => ⟨p.window_subset h.1,closedBall_subset_ball hr h.2⟩
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn (hz.smoothOn.continuousOn.mono hd)
  obtain ⟨L,hL⟩ := hc.exists_bound_of_continuousOn
    ((hz.smoothOn.continuousOn_fderivWithin p.unique (by simp)).mono hd)
  obtain ⟨B,hB,hb⟩ := R.fill_slope
  refine ⟨max 0 (max A (L*B)),le_max_left _ _,fun n x hx => ?_⟩
  have hx' := ball_subset_ball hr.le hx
  have hp : R.fillPoint s n x ∈ D := ⟨R.fill_window hs n hx',ball_subset_closedBall hx⟩
  refine ⟨(hA _ hp).trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  have hg := hz.smoothOn.differentiableOn (by simp) _ (hd hp)
  have he := hg.hasFDerivWithinAt.comp_hasFDerivAt x (R.fill_at s n hx')
    (eventually_of_mem (isOpen_ball.mem_nhds hx') fun _ h => R.fill_maps hs n h)
  rw [fill,he.fderiv]
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hL _ hp) (hb s n x hx') (norm_nonneg _) ((norm_nonneg _).trans (hL _ hp)))).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end Region
end Curvature.SpatialCap
