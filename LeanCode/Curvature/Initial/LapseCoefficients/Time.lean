import Curvature.Initial.LapseCoefficients.Spatial

/-!
# Time derivative of the inverse leaf metric

The vertical speed is controlled through its spatial derivatives.
Symmetry of the Hessian on the open extension gives the time
derivative of each slope. Freeze the lapse coordinate for this
calculation because the inverse metric only uses metric and slope.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.LapseCoefficients
open Parabolic.Graph (Field Label Ambient Plane Φ X slope speed)
open Continuity (times box gradLength tangentLength thetaExt)
open SpatialBounds (partialLength vLength DqLength thetaSize)
open Local (rotate)
open RicciCoordinates (Mat grad field form)
open Sobolev (axis)
open IncomingMultipliers (State)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open BranchEnergy (spatial)
open NormalLapseEstimate (W)
open LapseBridge (A)
open Parabolic.Graph (Rising pointMap)

theorem slope_first {f : Label → ℝ} {w : Label} (hf : DifferentiableAt ℝ f w)
    (i : Fin 2) : slope f w i = fderiv ℝ f w (0,axis i) :=
  ((hf.hasFDerivAt.comp w.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) w.1 w.2)).hasLineDerivAt
    (axis i)).lineDeriv

theorem slope_time {f : Label → ℝ} {J : Set ℝ} (h : Rising J f)
    {s : ℝ} (hs : s ∈ J) (y : Plane) (i : Fin 2) :
    HasDerivAt (fun t => slope f (t,y) i)
      (spatial i (fun z => speed f (s,z)) y) s := by
  let w := (s,y)
  let a : Label := (1,0)
  let b : Label := (0,axis i)
  have hw : w ∈ Parabolic.Graph.strip J := ⟨hs,trivial⟩
  have hh := h.smooth.contDiffAt (h.open_strip.mem_nhds hw)
  have hd := ((hh.fderiv_right (m := (∞:ℕ∞ω)) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hs' : (fun z => speed f (s,z)) = fun z => fderiv ℝ f (s,z) a :=
    funext fun _ => h.speed_eq (w := (s,_)) ⟨hs,trivial⟩
  have he : spatial i (fun z => speed f (s,z)) y = fderiv ℝ (fderiv ℝ f) w b a := by
    rw [hs',spatial]
    exact DFunLike.congr_fun
      (((Chart.hasFDerivAt_eval hd a).comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) s y)).fderiv) (axis i)
  rw [he,(hh.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).isSymmSndFDerivAt (by simp) b a]
  have hv := (Chart.hasFDerivAt_eval hd b).comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s y))
  refine hv.congr_of_eventuallyEq ?_
  filter_upwards [h.open_set.eventually_mem hs] with t ht
  exact slope_first ((h.smooth.contDiffAt (h.open_strip.mem_nhds
    (show (t,y) ∈ Parabolic.Graph.strip J from ⟨ht,trivial⟩))).differentiableAt (by simp)) i

variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)
local notation "g'" => rotate Q g₀
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap
local notation "ω" => W c' g' f' dt'
variable {s : ℝ} (hs : s ∈ times b) (y : Plane)

def timeSample (s : ℝ) (y : Plane) (t : ℝ) :=
  State.pack (g' (LapseBridge.X H t y)) (slope (LapseBridge.f H) (t,y))
    (Continuity.a g' f' dt' (s,y))

include H hs

theorem timePoint :
    HasDerivAt (fun t => LapseBridge.X H t y) (Parabolic.Graph.point 0 (dt' (s,y))) s := by
  rw [← speed_eq H hs y]
  exact pointMap.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s y).prodMk ((LapseBridge.chart H).rising.deriv
      (w := (s,y)) ⟨LapseBridge.before H hs,trivial⟩))

theorem timeLength : ‖Parabolic.Graph.point 0 (dt' (s,y))‖ ≤ 3 := by
  have hw : (s,y) ∈ box b := ⟨hs,trivial⟩
  apply le_of_sq_le_sq _ (by norm_num)
  rw [Parabolic.Graph.point_norm_sq,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
  nlinarith [H.measures.dt_bound (s,y) hw,H.measures.positive (s,y) hw]

theorem timeMetric (j l : Fin 3) :
    HasDerivAt (fun t => g' (LapseBridge.X H t y) j l)
      (fderiv ℝ g' (LapseBridge.X H s y) (Parabolic.Graph.point 0 (dt' (s,y))) j l) s :=
  (RicciCoordinates.coord j l).hasFDerivAt.comp_hasDerivAt s
    ((H.measures.metric.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (timePoint H hs y))

theorem timeSample_eq : timeSample H s y s = sample H s y := by
  rw [timeSample,LapseBridge.X_eq H hs,LapseBridge.f,GraphExtension.slope_at hs.1]
  rfl

theorem timeSample_diff : DifferentiableAt ℝ (timeSample H s y) s := by
  apply differentiableAt_pi.mpr
  rintro (⟨j,l⟩|i|_)
  · exact (timeMetric H hs y j l).differentiableAt
  · exact (slope_time (LapseBridge.chart H).rising (LapseBridge.before H hs) y i).differentiableAt
  exact differentiableAt_const _

theorem timeSample_bound :
    ‖deriv (timeSample H s y) s‖ ≤ Coefficient.K * 1296 * ω (s,y) := by
  have hp := W_nonneg H (s := s) y
  have hc := Coefficient.positive
  have hd := differentiableAt_pi.mp (timeSample_diff H hs y)
  rw [deriv_pi hd]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun t => ?_
  rw [Real.norm_eq_abs]
  rcases t with ⟨j,l⟩ | i | _
  · change |deriv (fun t => g' (LapseBridge.X H t y) j l) s| ≤ _
    rw [(timeMetric H hs y j l).deriv,LapseBridge.X_eq H hs]
    refine (metric_partial ..).trans ?_
    have h₁ : 3 * ‖Parabolic.Graph.point 0 (dt' (s,y))‖ ≤ Coefficient.K * 1296 := by
      linarith [timeLength H hs y,Coefficient.one]
    exact mul_le_mul h₁ ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _) (by positivity)
  · change |deriv (fun t => slope (LapseBridge.f H) (t,y) i) s| ≤ _
    rw [(slope_time (LapseBridge.chart H).rising (LapseBridge.before H hs) y i).deriv]
    exact spatial_speed H hs y i
  change |deriv (fun _ : ℝ => Continuity.a g' f' dt' (s,y)) s| ≤ _
  rw [deriv_const',abs_zero]
  positivity

theorem time_A (i j : Fin 2) :
    |LapseBridge.time (A H i j) s y| ≤ constant * ω (s,y) := by
  have hx : timeSample H s y s ∈ State.K := (timeSample_eq H hs y).symm ▸ sample_mem H hs y
  let e := Coefficient.inverse i j
  have hd := ((e.smooth hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
    (timeSample_diff H hs y).hasDerivAt
  change |deriv (e.eval ∘ timeSample H s y) s| ≤ _
  rw [hd.deriv,← Real.norm_eq_abs,constant,mul_assoc]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (Coefficient.bound.choose_spec.2 e _ hx)
      (timeSample_bound H hs y) (norm_nonneg _) Coefficient.positive.le)

theorem dK (i j : Fin 2) : |LapseBridge.dK H i j s y| ≤ constant * ω (s,y) := by
  unfold LapseBridge.dK LapseBridge.time LapseBridge.K
  rw [deriv_sub_const]
  exact time_A H hs y i j

end Curvature.Initial.LapseCoefficients
