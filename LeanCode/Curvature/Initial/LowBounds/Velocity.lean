import Curvature.Initial.LowBounds.Metric
import Curvature.Initial.LapseCoefficients.Horizontal
import Curvature.Initial.SelectedStrip.Geometry

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.LowBounds
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ slope)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  gradA cartesian scalarGrad Na projection covVector length frame)
open SpatialBounds (partialLength vLength vSharp DqLength NvLength thetaSize firstLength secondLength)
open Local (rotate)
open RicciCoordinates (Mat grad field form)
open Sobolev (axis)
open ForcedStrip (Phase Low)
open ForcedStrip.Norms (stripLp stripSup leafLp timeSup mixedLp mixedH magnitude)
open StripParabolic.Transport (position)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


open IncomingMultipliers (State)

def model (z : State) : Ambient :=
  (State.lapse z * State.weight z) • axis 2 - State.lapse z • State.normal z

theorem smooth_model {z : State} (hz : z ∈ State.K) : ContDiffAt ℝ (∞:ℕ∞ω) model z :=
  ((State.lapse.contDiff.contDiffAt.mul (State.weight_smooth hz)).smul contDiffAt_const).sub
    (State.lapse.contDiff.contDiffAt.smul (State.normal_smooth hz))

theorem compact_model : ∃ K : ℝ, 1 ≤ K ∧ ∀ z ∈ State.K, ‖fderiv ℝ model z‖ ≤ K := by
  obtain ⟨B,hB⟩ := State.compact.exists_bound_of_continuousOn
    (f := fderiv ℝ model) (fun z hz =>
    ((smooth_model hz).fderiv_right (m := (∞:ℕ∞ω)) (by simp)).continuousAt.continuousWithinAt)
  exact ⟨max 1 B,le_max_left ..,fun z hz => (hB z hz).trans (le_max_right ..)⟩

def K := compact_model.choose

theorem K_pos : 0 < K := zero_lt_one.trans_le compact_model.choose_spec.1

theorem foot_le (F : Phase) (w : Sphere) (v : Ambient) : ‖F.foot w v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  conv_rhs => rw [← EntireGraph.project (F.orthogonal w) v,Local.norm_map (F.orthogonal w),
    Parabolic.Graph.point_norm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem length_le {G : Mat 3} (hc : EntireGraph.Comparable G) (v : Ambient) :
    length G v ≤ 2 * ‖v‖ := by
  rw [length]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [(hc v).2,sq_nonneg ‖v‖]⟩

def components (F : Phase) (g : Field) (w : Sphere) (z : Label) :=
  F.foot w (F.drift g w (F.X w z))

variable {C ε d CL CG : ℝ} {g k : Field} {F : Phase} {w : Sphere} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}
    (H : TrialPrefix C ε g k (F.Q w) u 2 d) (he : EqOn (F.f w) u.solution.f (box 2))
local notation "Q" => F.Q w
local notation "R" => euclideanOperator (F.Q w)
local notation "g'" => rotate (F.Q w) g
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap
local notation "N'" => Parabolic.Graph.normal g' f'
local notation "a'" => Continuity.a g' f' dt'
local notation "π'" => projection g' f'
local notation "σ'" => SpatialBounds.Bounds 2 c' (F.Q w) g f' dt' ε d CL CG


open NormalLapseEstimate (W)
open LapseCoefficients (sample sample_mem sample_smooth sample_bound W_nonneg)
local notation "ω" => W c' g' f' dt'
local notation "V" => F.drift g w
variable {s : ℝ} (hs : s ∈ times 2) (y : Plane)
local notation "X" => F.X w (s,y)

def velocity (F : Phase) (g : Field) (w : Sphere) (s : ℝ) (y : Plane) :=
  F.drift g w (F.X w (s,y))

include H he

theorem component_eq {z : Label} (hz : z ∈ box 2) :
    components F g w z = SelectedStrip.drift g' f' dt' z := by
  rw [components,HorizontalGraph.drift H he hz,SelectedStrip.drift,neg_smul]
  rfl

theorem velocity_eq {z : Label} (hz : z ∈ box 2) :
    V (F.X w z) = R (dt' z • axis 2 - a' z • N' z) := by
  rw [Phase.drift,F.labels_X w hz,dt_eq H he hz,lapse_eq H he hz,normal_eq H he hz,
    map_sub,map_smul,map_smul,F.last]

theorem velocity_diff {z : Label} (hz : z ∈ box 2) :
    DifferentiableWithinAt ℝ V (F.S w) (F.X w z) := by
  have hp := H.prefix
  have hn := hp.smooth_normal H.measures.metric H.measures.definite
  have ha := hp.smooth_a H.measures.metric H.measures.definite
  have hc : ContDiffOn ℝ (∞:ℕ∞ω)
      (fun z => R (dt' z • axis 2 - a' z • N' z)) (box c') :=
    (R).contDiff.comp_contDiffOn
      ((hp.smooth_dt.smul contDiffOn_const).sub (ha.smul hn))
  exact differentiable_pull H he (fun z hz => velocity_eq H he hz)
    (hc.differentiableOn (by simp) _ (Continuity.box_mono hp.le_cap hz)) hz

theorem normal_le {z : Label} (hz : z ∈ box 2) : ‖F.N g w (F.X w z)‖ ≤ 2 := by
  rw [normal_eq H he hz,Local.norm_map (F.orthogonal w)]
  refine (LapseCoefficients.euclidean (H.measures.bounds (Φ f' z)) _).trans_eq ?_
  rw [length,Parabolic.Graph.normal,Parabolic.Graph.form_N_self (H.measures.definite _),
    Real.sqrt_one,mul_one]

theorem velocity_le {z : Label} (hz : z ∈ box 2) : ‖V (F.X w z)‖ ≤ 5 := by
  rw [Phase.drift,F.labels_X w hz,dt_eq H he hz,lapse_eq H he hz]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,norm_smul,show ‖w.val‖ = 1 from mem_sphere_zero_iff_norm.mp w.property,
    Real.norm_of_nonneg (H.measures.positive _ hz).le,
    Real.norm_of_nonneg (StripParabolic.lapse_pos H.measures hz).le]
  exact (add_le_add (mul_le_mul_of_nonneg_right (H.measures.dt_bound z hz) zero_le_one)
    (mul_le_mul (H.lapse _ hz).2 (normal_le H he hz) (norm_nonneg _) (by norm_num))).trans
    (by norm_num)

theorem velocity_small (h : σ') {z : Label} (hz : z ∈ box 2) :
    ‖V (F.X w z)‖ ≤ (3 * CG + 2 * CL) * ε := by
  let n := F.N g w (F.X w z)
  have heq : V (F.X w z) = (dt' z - 1) • w.val - (a' z - 1) • n - (n - w.val) := by
    rw [Phase.drift,F.labels_X w hz,dt_eq H he hz,lapse_eq H he hz,sub_smul,sub_smul,
      one_smul,one_smul]
    unfold n
    abel
  rw [heq]
  refine (norm_sub_le ..).trans ((add_le_add (norm_sub_le ..) (normal_pointwise H he h hz)).trans ?_)
  rw [norm_smul,norm_smul,show ‖w.val‖ = 1 from mem_sphere_zero_iff_norm.mp w.property,
    Real.norm_eq_abs,Real.norm_eq_abs]
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_right (point_errors H h hz).2 zero_le_one)
    (mul_le_mul (h.geometry.lapse z hz) (normal_le H he hz) (norm_nonneg _)
      (mul_nonneg h.local_positive.le h.size_nonnegative))) le_rfl).trans_eq (by ring)

include hs

theorem model_eq : velocity F g w s = (R) ∘ model ∘ sample H s := by
  funext t
  rw [velocity,velocity_eq H he (show (s,t) ∈ box 2 from ⟨hs,trivial⟩)]
  change R _ = R ((a' (s,t) * Parabolic.Graph.weight g' f' (s,t)) • axis 2 - a' (s,t) • N' (s,t))
  rw [Continuity.a,Parabolic.Graph.weight,
    div_mul_cancel₀ _ (Parabolic.Graph.W_pos (H.measures.definite _) _).ne']

theorem velocity_derivative :
    fderiv ℝ (velocity F g w s) y =
      (fderivWithin ℝ V (F.S w) X).comp (F.push w s y) := by
  have hz : (s,y) ∈ box 2 := ⟨hs,trivial⟩
  have hv := (velocity_diff H he hz).hasFDerivWithinAt
  have hX := ((F.chart w hs).1.differentiable (by simp) y).hasFDerivAt
  exact (hv.comp_hasFDerivAt y hX
    (.of_forall fun t => F.mem w (show (s,t) ∈ box 2 from ⟨hs,trivial⟩))).fderiv

theorem velocity_smooth : DifferentiableAt ℝ (velocity F g w s) y := by
  rw [model_eq H he hs]
  exact (R).differentiableAt.comp y
    (((smooth_model (sample_mem H hs y)).differentiableAt (by simp)).comp y
      ((sample_smooth H hs).differentiable (by simp) y))

theorem velocity_partial (i : Fin 2) :
    ‖fderiv ℝ (velocity F g w s) y (axis i)‖ ≤ K * 1296 * ω (s,y) := by
  have hm := sample_mem H hs y
  have hh := (((smooth_model hm).differentiableAt (by simp)).hasFDerivAt.comp y
    ((sample_smooth H hs).differentiable (by simp) y).hasFDerivAt)
  rw [model_eq H he hs,((R).hasFDerivAt.comp y hh).fderiv,ContinuousLinearMap.comp_apply,
    Local.norm_map (F.orthogonal w),ContinuousLinearMap.comp_apply,mul_assoc]
  exact ((fderiv ℝ model _).le_opNorm _).trans
    (mul_le_mul (compact_model.choose_spec.2 _ hm) (sample_bound H hs y i) (norm_nonneg _) K_pos.le)

end Curvature.Initial.LowBounds
