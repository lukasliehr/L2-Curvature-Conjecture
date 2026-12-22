import Curvature.Initial.StripSelection.Domain
import Curvature.Parabolic.Continuation.GraphEquation.Rewrite
import Curvature.Parabolic.Interior.Basic

/-!
# Common height and first derivative estimates on a selected strip

For `st:fd096-2:overlap-cylinder`, the constants are chosen before
the cutoff datum and before the rotated axes. At the two faces the
time derivative is taken within the interval.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.OverlapCylinder
open Parabolic.Graph (Field Ambient Label Plane Φ point slope strip horizontal vertical)
open Parabolic.Continuation (remainder)
open Parabolic.Interior (Event Q D)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open Continuity (times box Prefix)
open Extension.Classical (Setup Matrix3)
open Strip (Uniform)
open StripSelection (Frame phase)
open SelectedStrip (Preparation)

set_option maxHeartbeats 450000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}
    {f dt : Label → ℝ} {M η : ℝ} {z z₀ : Event} {x : Ambient}

def ℓ : ℝ := 1/64
def shell := {x : Ambient | 11/16 ≤ ‖x‖ ∧ ‖x‖ ≤ 25/16}
def K (P : Preparation p) := max 1 P.CG
def threshold (P : Preparation p) := min P.threshold (1/(128 * K P))

theorem K_one (P : Preparation p) : 1 ≤ K P := le_max_left ..

theorem threshold_mem (P : Preparation p) : threshold P ∈ Ioc (0:ℝ) P.threshold := by
  have hk := K_one P
  exact ⟨lt_min P.threshold_pos (by positivity),min_le_left ..⟩

theorem small (P : Preparation p) (h : η ≤ threshold P) : K P * η ≤ 1/128 := by
  have hk := K_one P
  have he := (le_div_iff₀' (by positivity)).mp (le_min_iff.mp h).2
  linarith only [he]

structure Result (f dt : Label → ℝ) (M η : ℝ) : Prop where
  graph : Prefix 2 f dt
  small : M * η ≤ 1/128
  bound : ∀ z ∈ box 2, |remainder f z| + ‖slope f z‖ + |dt z - 1| ≤ M * η

private theorem point_bound (g : Field) (f dt : Label → ℝ) (z : Label) :
    |remainder f z| + ‖slope f z‖ + |dt z - 1| ≤ SpatialBounds.pointError g f dt z := by
  unfold SpatialBounds.pointError remainder
  dsimp only
  rw [add_comm (|f z - z.1|),add_right_comm _ (|f z - z.1|)]
  exact add_le_add (add_le_add
    ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
    le_rfl) le_rfl

theorem estimate (P : Preparation p) (d : CutoffInput p)
    (hs : d.d.η.toReal ≤ threshold P)
    (U : Uniform d.d.η.toReal P.D₀ P.CL P.CG d.g d.k)
    {R : Matrix3} (hR : Rᵀ*R = 1) :
    Result (U.member R hR).graph.solution.f (U.member R hR).graph.solution.dt
      (K P) d.d.η.toReal := by
  let v := U.member R hR
  have hb : (2:ℝ) ∈ Icc (-1:ℝ) 2 := right_mem_Icc.mpr (by norm_num)
  refine ⟨Continuity.incoming_prefix v.graph (right_mem_Icc.mpr (by norm_num)) v.later,
    small P hs,fun z hz => ?_⟩
  exact (point_bound _ _ _ z).trans (((v.bounds 2 hb).geometry.pointwise z hz).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) ENNReal.toReal_nonneg))

namespace Result
variable (h : Result f dt M η)
include h

theorem D_eq (hz : z ∈ box 2) : D (remainder f) z = slope f z := by
  apply PiLp.ext
  intro i
  rw [Parabolic.Interior.D_apply]
  change fderiv ℝ (fun y => f (z.1,y) - z.1) z.2 _ = _
  rw [fderiv_sub_const,h.graph.spatial_regular.slope_apply hz.1]

theorem time (hz : z ∈ box 2) :
    HasDerivWithinAt (fun s => remainder f (s,z.2)) (dt z - 1) (times 2) z.1 :=
  (h.graph.time.derivative _ hz.1 z.2).sub (hasDerivAt_id' _).hasDerivWithinAt

theorem derivatives (hz : z ∈ box 2) :
    |remainder f z| + ‖D (remainder f) z‖ +
      |derivWithin (fun s => remainder f (s,z.2)) (times 2) z.1| ≤ M*η := by
  rw [h.D_eq hz,(h.time hz).derivWithin
    (uniqueDiffOn_Icc (by norm_num : (-2:ℝ) < 2) _ hz.1)]
  exact h.bound z hz

theorem value (hz : z ∈ box 2) : |remainder f z| ≤ M*η :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans
    ((le_add_of_nonneg_right (abs_nonneg _)).trans (h.bound z hz))

theorem gradient (hz : z ∈ box 2) : ‖slope f z‖ ≤ M*η :=
  (le_add_of_nonneg_left (abs_nonneg _)).trans
    ((le_add_of_nonneg_right (abs_nonneg _)).trans (h.bound z hz))

theorem speed (hz : z ∈ box 2) : dt z ∈ Icc (1/2:ℝ) 2 := by
  have hb : |dt z - 1| ≤ 1/128 :=
    (le_add_of_nonneg_left (by positivity)).trans ((h.bound z hz).trans h.small)
  constructor <;> linarith only [(abs_le.mp hb).1,(abs_le.mp hb).2]

theorem top (y : Plane) : 7/4 < f (2,y) := by
  have hb : |f (2,y)-2| ≤ 1/128 :=
    (h.value (z := (2,y)) ⟨right_mem_Icc.mpr (by norm_num),trivial⟩).trans h.small
  linarith only [(abs_le.mp hb).1]

end Result
end Curvature.Initial.OverlapCylinder
