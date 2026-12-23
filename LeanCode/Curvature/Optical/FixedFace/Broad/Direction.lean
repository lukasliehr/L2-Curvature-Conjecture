import Curvature.Optical.AngularGeometry.SphereAngles
import Curvature.Optical.FixedFace.Broad.Continuity
import Curvature.Optical.FixedFace.Broad.Ordinary
import Curvature.Optical.FixedFace.Broad.PlaneNorms

/-!
# A face and an angular direction for the broad estimates

`st:fd114-1:face`. The inputs (i)–(iv) are joined with a sign ε, an angle ω, a level z, a round
basis of `ω^⊥` and a round unit vector v. The signed fields of `U = εu_ε` are the fields of the
increasing phase `-U`, whose angular derivatives are taken at fixed spacetime points and pulled back
by `φ_z` afterwards. Every magnitude is continuous up to the caps, so all extended norms on
`[0,s] × ℝ²` have Borel arguments.
-/

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open Angular (Sphere ChartPlane planeAt)
open AngularGeometry (ChartNorm PositivePhase SpherePhase direction one two)
open AngularGeometry.NormalSlab (diff)
open Bel (ChartPoint ChartSpace)
open Chart (Form)
open Cylinder (Base domain)
open NormalData (Sign)
open NormalizedPhase (AngularBasis)
open PhaseFields
open PhaseSlab (vsize)
open Sharp (X)

/-- **Definition** `st:fd114-1:face`. The inputs (i)–(iv) of the broad estimates, the sign ε, the
angle ω, the level z of the face `{U = z}`, a round orthonormal basis of `ω^⊥` and a round unit
vector v. The constants `η_*(Λ)`, `c_ord` and `C_ord` are `Lapse.provisionalThreshold`,
`ordinaryThreshold` and `ordinaryCost`. -/
structure FaceDirection (K Λ s h η : ℝ) extends BroadInputs K Λ s h η where
  σ : Sign
  θ : Sphere
  level : ℝ
  a : AngularBasis θ
  v : planeAt θ
  unit : ‖v‖ = 1

/-- The magnitudes of the angular derivatives: `W`, `p`, `C`, `Z`, the full derivatives `d_ωχ[v]`
and `d_ωζ[v]`, `|DW|` and `|DW|_obs`, `∇_Pp`, `Lp`, `∇^P_LC`, `∇^P_LZ`, `D_LW`, `a_P`, `a_V`, `Vb`,
`Bb` and `d_ωd[v]`. -/
inductive TurnLength
  | W | p | C | Z | chi | zeta | DW | observer | slope | rate | LC | LZ | LW | aP | aV | Vb | Bb | d

namespace FaceDirection

variable {K Λ s h η : ℝ} (I : FaceDirection K Λ s h η)

/-- The increasing phase `-U`, whose geometric fields are the signed fields of `U = εu_ε`. -/
def wave : SpherePhase I.slab.product := I.sphere I.σ

/-- The inverse chart of (ii) at the chosen angle. -/
def coords : Charts I.slab K := I.toSlabInputs.chart I.σ I.a

/-- The face `H = [0,s] × ℝ²` with the metrics γ_t, the lapse and the projection connection. -/
def leaf : PlaneEnergy K s := I.coords.plane I.level (full I.slab)

/-- The ordered list `𝓕 = (χ,ζ,κ,κ̄,d,ν,k_P)` of fields on the face. -/
def first (i : Fin 7) : Sharp.Frame.SlabField 0 (Charts.listRank i) := I.coords.listField I.level i

/-- The slice map `Φ̃_t(ℓ,y) = (t,Φ_t(ℓ,y))`. -/
def slice (t : ℝ) (w : ℝ × X) : ChartPoint := (t,I.coords.Φ t w)

/-- The restriction `φ_z(t,y) = Φ̃_t(z,y)` to the face. -/
def point (y : Base) : ChartPoint := I.slice y.1 (I.level,y.2)

/-- The vector v as a tangent vector of the sphere. -/
def turn : TangentSpace 𝓘(ℝ,ChartPlane) I.θ := direction I.θ I.v

/-! ### Angular derivatives at fixed spacetime points -/

/-- `W = d_ωV[v]`. -/
def W (q : ChartPoint) : ChartPoint := I.wave.W q I.θ I.turn

/-- `p = d_ωb[v]`. -/
def p (q : ChartPoint) : ℝ := I.wave.bdot q I.θ I.turn

/-- `C = (d_ωχ[v])|_{TP×TP}`, extended by the projection. -/
def C (q : ChartPoint) : Form ChartPoint := I.wave.dchi q I.θ I.turn

/-- `Z = (d_ωζ[v])|_{TP}`, extended by the projection. -/
def Z (q : ChartPoint) : ChartPoint →L[ℝ] ℝ := I.wave.dzeta q I.θ I.turn

/-- The full derivative `d_ωχ[v]` of the form extended by the projection. -/
def chiTurn (q : ChartPoint) : Form ChartPoint :=
  AngularGeometry.angular ChartPlane (fun θ' => (I.wave.jet q θ').chi) I.θ I.turn

/-- The full derivative `d_ωζ[v]` of the covector extended by the projection. -/
def zetaTurn (q : ChartPoint) : ChartPoint →L[ℝ] ℝ :=
  AngularGeometry.angular ChartPlane (fun θ' => (I.wave.jet q θ').zeta) I.θ I.turn

/-- `d_ωd[v]`. -/
def dTurn (q : ChartPoint) : ℝ :=
  AngularGeometry.angular ChartPlane (fun θ' => (I.wave.jet q θ').d) I.θ I.turn

/-- The spacetime derivative `DW`. -/
def DW (q : ChartPoint) : ChartPoint →L[ℝ] ChartPoint := I.slab.product.cov q I.W

/-- The magnitudes on the slab. Screen slots have the metric of the cuts, spatial slots the slice
metric and spacetime slots the observer metric. -/
def length : TurnLength → ChartPoint → ℝ
  | .W, q => √(I.slab.product.metric q (I.W q) (I.W q))
  | .p, q => |I.p q|
  | .C, q => I.wave.size q I.θ (two (I.C q))
  | .Z, q => I.wave.size q I.θ (one (I.Z q))
  | .chi, q => PhaseSlab.size I.slab.product q (two (I.chiTurn q))
  | .zeta, q => PhaseSlab.size I.slab.product q (one (I.zetaTurn q))
  | .DW, q => turnSize I.wave q I.θ (I.DW q)
  | .observer, q => turnObserver I.slab.product q (I.DW q)
  | .slope, q => I.wave.size q I.θ (one (I.wave.gradP I.θ I.p q))
  | .rate, q => |diff I.slab.times I.p q (I.wave.L q I.θ)|
  | .LC, q => I.wave.size q I.θ (I.wave.DP I.θ (fun q => two (I.C q)) q (I.wave.L q I.θ))
  | .LZ, q => I.wave.size q I.θ (I.wave.DP I.θ (fun q => one (I.Z q)) q (I.wave.L q I.θ))
  | .LW, q => vsize I.slab.product q (I.DW q (I.wave.L q I.θ))
  | .aP, q => I.wave.size q I.θ (one (I.wave.jet q I.θ).v)
  | .aV, q => |(I.wave.jet q I.θ).qn|
  | .Vb, q => |diff I.slab.times (fun q => I.wave.b q I.θ) q (I.wave.N q I.θ)|
  | .Bb, q => |diff I.slab.times (fun q => I.wave.b q I.θ) q (I.wave.B q I.θ)|
  | .d, q => |I.dTurn q|

theorem length_nonneg (m : TurnLength) (q : ChartPoint) : 0 ≤ I.length m q := by
  cases m
  case W => exact Real.sqrt_nonneg _
  case p | rate | aV | Vb | Bb | d => exact abs_nonneg _
  case C | Z | slope | LC | LZ | aP => exact I.wave.size_nonneg _
  case chi | zeta => exact PhaseSlab.size_nonneg _ _
  case DW => exact turnSize_nonneg _
  case observer => exact turnObserver_nonneg _
  case LW => exact vsize_nonneg _ _

/-! ### Continuity of the magnitudes -/

theorem W_contDiff : ContDiffOn ℝ ∞ I.W (Lapse.slab s) := W_smooth I.wave I.θ I.turn

theorem p_contDiff : ContDiffOn ℝ ∞ I.p (Lapse.slab s) := bdot_smooth I.wave I.θ I.turn

theorem DW_continuousOn : ContinuousOn I.DW (Lapse.slab s) :=
  (covW_smooth I.wave I.θ I.turn).continuousOn

theorem along_continuousOn {f : ChartPoint → ℝ} {Y : ChartPoint → ChartPoint}
    (hf : ContDiffOn ℝ ∞ f (Lapse.slab s)) (hY : ContDiffOn ℝ ∞ Y (Lapse.slab s)) :
    ContinuousOn (fun q => |diff I.slab.times f q (Y q)|) (Lapse.slab s) :=
  ((hf.fderivWithin I.slab.unique (m := ∞) (by simp)).continuousOn.clm_apply hY.continuousOn).abs

/-- Every magnitude is continuous on the slab, caps included. -/
theorem length_continuousOn (m : TurnLength) : ContinuousOn (I.length m) (Lapse.slab s) := by
  have hb : ContDiffOn ℝ ∞ (fun q => I.wave.b q I.θ) (Lapse.slab s) := b_smooth I.wave I.θ
  have hW := I.W_contDiff.continuousOn
  cases m
  case W => exact ((I.slab.metric_smooth.continuousOn.clm_apply hW).clm_apply hW).sqrt
  case p => exact I.p_contDiff.continuousOn.abs
  case C => exact screen_continuousOn (dchi_tensor I.wave I.θ I.turn)
  case Z => exact screen_continuousOn (dzeta_tensor I.wave I.θ I.turn)
  case chi => exact size_continuousOn (chi_turn_smooth I.wave I.θ I.turn).continuousOn
  case zeta => exact size_continuousOn (zeta_turn_smooth I.wave I.θ I.turn).continuousOn
  case DW => exact turnSize_continuousOn I.wave I.θ I.DW_continuousOn
  case observer => exact turnObserver_continuousOn I.DW_continuousOn
  case slope => exact slope_continuousOn I.wave I.θ I.p_contDiff
  case rate => exact I.along_continuousOn I.p_contDiff (L_smooth I.wave I.θ)
  case LC => exact screen_continuousOn (dchi_transport I.wave I.θ I.turn)
  case LZ => exact screen_continuousOn (dzeta_transport I.wave I.θ I.turn)
  case LW =>
    exact vsize_continuousOn (I.DW_continuousOn.clm_apply (L_smooth I.wave I.θ).continuousOn)
  case aP => exact screen_continuousOn (v_tensor I.wave I.θ)
  case aV => exact (qn_smooth I.wave I.θ).continuousOn.abs
  case Vb => exact I.along_continuousOn hb (N_smooth I.wave I.θ)
  case Bb => exact I.along_continuousOn hb (B_smooth I.wave I.θ)
  case d => exact (d_turn_smooth I.wave I.θ I.turn).continuousOn.abs

theorem point_maps : MapsTo I.point (domain s) (Lapse.slab s) :=
  I.coords.faceIn_maps I.level (full I.slab)

theorem point_continuousOn : ContinuousOn I.point (domain s) :=
  (I.coords.faceIn_on I.level (full I.slab)).continuousOn

/-- The magnitude on `[0,s] × ℝ²`, with values in `[0,∞]`. -/
def magnitude (m : TurnLength) : Base → ℝ≥0∞ :=
  (domain s).indicator fun y => ENNReal.ofReal (I.length m (I.point y))

/-- The magnitudes on the face are Borel functions. -/
theorem magnitude_measurable (m : TurnLength) : Measurable (I.magnitude m) := by
  have hm : MeasurableSet (domain s) := measurableSet_Icc.prod .univ
  have h : ContinuousOn (fun y => ENNReal.ofReal (I.length m (I.point y))) (domain s) :=
    ENNReal.continuous_ofReal.comp_continuousOn
      ((I.length_continuousOn m).comp I.point_continuousOn I.point_maps)
  classical
  rw [magnitude,← piecewise_eq_indicator]
  exact h.measurable_piecewise continuousOn_const hm

/-- The five norms on the part A of the face, for `dt dy` in `S` and `Q` and for `n dt dA_t`
otherwise. The norm `‖·‖_𝒯` is `S`. -/
def norm (A : Set Base) (N : ChartNorm) (m : TurnLength) : ℝ≥0∞ :=
  N.eval s I.leaf.weight (A.indicator (I.magnitude m))

/-- The norms on the initial cut `P₀` with `dA_0`. -/
def capNorm (r : ℝ≥0∞) (m : TurnLength) : ℝ≥0∞ :=
  eLpNorm (fun y : X => I.length m (I.point (0,y))) r (I.leaf.area 0)

/-- The size `r = Q(χ) + Q(d) + Q(κ̄) + Q(ζ)`. -/
def raySum : ℝ≥0∞ :=
  I.leaf.Q (I.first 0) + I.leaf.Q (I.first 4) + I.leaf.Q (I.first 3) + I.leaf.Q (I.first 1)

end FaceDirection

end Curvature.Optical.FixedFace
