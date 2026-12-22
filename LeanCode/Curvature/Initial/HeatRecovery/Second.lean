import Curvature.Initial.HeatRecovery.Trace

/-!
# Bounding the intrinsic leaf Hessian

For `st:fd067-2:heat-q`, compare each horizontal entry to its
ordered Cartesian second partial. The connection is multiplied
by the first horizontal derivative, not by a derivative of a
projected frame. The continuous upper bound for the connection
allows estimation in the product volume without any separate
regularity hypothesis on its entries.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HeatRecovery
open Parabolic.Graph (Field Ambient Label Plane Φ speed)
open Continuity (times box Prefix bulk leafSup a gradLength tangentLength thetaLength Na tensorLength)
open SpatialBounds (thetaSize vSharp vLength DvLength DqLength D2aLength)
open NormalLapseEstimate (L R₀)
open GraphExtension (plus U)
open RicciCoordinates (Mat form field)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C CD ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label} {s : ℝ}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (Local.rotate Q g) (Local.rotate Q k) S}

open StripParabolic (space)
open SpatialBounds (partialLength gammaConnection)
open Continuity (frame projected)

def array (p : Label → ℝ) (w : Label) :=
  ∑ i : Fin 2, ∑ j : Fin 2, |space i (space j p) w|

def change (c : ℝ) (g : Field) (f dt : Label → ℝ) (w : Label) :=
  thetaSize c g f dt w + partialLength g (Φ f w)

def majorant (c : ℝ) (g : Field) (f dt : Label → ℝ) (w : Label) :=
  array (deviation g f dt) w + 900000 * (gradLength c g f dt w * change c g f dt w)

theorem bilinear {B : Chart.Form Plane} {R : ℝ} (hb : ∀ i j : Fin 2, |B (axis i) (axis j)| ≤ R)
    {v z : Plane} (hv : ‖v‖ ≤ 2) (hz : ‖z‖ ≤ 2) :
    |B v z| ≤ 16 * R := by
  have hr := (abs_nonneg _).trans (hb 0 0)
  have he (i j : Fin 2) : |z j * (v i * B (axis i) (axis j))| ≤ 2 * (2 * R) := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul ((PiLp.norm_apply_le _ _).trans hz)
      (mul_le_mul ((PiLp.norm_apply_le _ _).trans hv) (hb _ _) (abs_nonneg _) (by norm_num))
      (by positivity) (by norm_num)
  conv_lhs => rw [← Sobolev.sum_coord_axis v,← Sobolev.sum_coord_axis z]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (b := ∑ _ : Fin 2, ∑ _ : Fin 2, 2 * (2*R)) ?_ (by simp; linarith)
  exact Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum fun i _ => he i j)

theorem connection_entry (g : Field) (f : Label → ℝ) (w : Label) (i j : Fin 2) :
    ‖Chart.christoffel (γ g f w.1) w.2 (axis i) (axis j)‖ ≤ gammaConnection g f w := by
  let A := Chart.christoffel (γ g f w.1) w.2
  let G := fun l k : Fin 2 => ‖A (axis l) (axis k)‖ ^ 2
  exact Real.le_sqrt_of_sq_le
    ((Finset.single_le_sum (f := G i) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun l => ∑ k, G l k)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)))

variable (H : TrialPrefix C ε g k Q u b d)
local notation "g'" => Local.rotate Q g
local notation "k'" => Local.rotate Q k
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

include H
local notation "θ" => thetaSize c' g' f' dt'
local notation "da" => gradLength c' g' f' dt'
local notation "v'" => vLength c' g' f' dt'
local notation "p'" => deviation g' f' dt'
local notation "K" => IncomingAll.constant C
local notation "μ" => volume.restrict (box b)

local notation "D₂" => D2aLength c' g' f' dt'
local notation "U" => majorant c' g' f' dt'
local notation "G" => change c' g' f' dt'

theorem derivative_le (hs : s ∈ times b) (y : Plane) :
    ‖fderiv ℝ (fun z => p' (s,z)) y‖ ≤ 2 * da (s,y) := by
  rw [← EntireGraph.norm_gradient]
  exact (LapseRecovery.slice_gradient (LapseBridge.chart H) H.prefix
    (NormalLapseEstimate.speed_eq H) H.measures hs y).trans
      (mul_le_mul_of_nonneg_left (LapseRecovery.v_le H.toNormalizedPrefix
        (show (s,y) ∈ box b from ⟨hs,trivial⟩)) (by norm_num))

theorem hessian_entry (hw : w ∈ box b) (i j : Fin 2) :
    |Hessian g' f' dt' w (axis i) (axis j)| ≤ U w := by
  let q := fun z => p' (w.1,z)
  have hs : ContDiff ℝ ∞ q := (lapse_data H).slice_smooth [] hw.1
  have hd := (hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp) w.2
  have he : fderiv ℝ (fderiv ℝ q) w.2 (axis i) (axis j) = space i (space j p') w :=
    (DFunLike.congr_fun (Chart.hasFDerivAt_eval hd.hasFDerivAt (axis j)).fderiv (axis i)).symm
  have hh : |space i (space j p') w| ≤ array p' w :=
    (Finset.single_le_sum (f := fun k => |space i (space k p') w|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a => ∑ k, |space a (space k p') w|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hg : gammaConnection g' f' w ≤ 450000 * G w :=
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (PrefixTilt.connection H.toNormalizedPrefix w hw)
  let V := Chart.christoffel (γ g' f' w.1) w.2 (axis i) (axis j)
  change |Chart.scalarHessian (γ g' f' w.1) q w.2 (axis i) (axis j)| ≤ _
  rw [Chart.scalarHessian,Chart.oneFormD_apply,he]
  refine (abs_sub ..).trans (add_le_add hh ?_)
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ q w.2).le_opNorm V).trans ((mul_le_mul
    (derivative_le H hw.1 w.2) ((connection_entry g' f' w i j).trans hg)
    (norm_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).trans_eq (by ring))

theorem d2a_pointwise (hw : w ∈ box b) : D₂ w ≤ 48 * U w := by
  have hu := (abs_nonneg _).trans (hessian_entry H hw 0 0)
  let e := frame (g' (Φ f' w))
  have he (i j : Fin 3) : |SpatialBounds.D2a c' g' f' dt' w (e i) (e j)| ≤ 16 * U w := by
    rw [projected_hessian H hw]
    exact bilinear (hessian_entry H hw) (frame_projected H hw i) (frame_projected H hw j)
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have hh (i : Fin 3) : ∑ j, SpatialBounds.D2a c' g' f' dt' w (e i) (e j)^2 ≤
      3 * (16 * U w)^2 :=
    PrefixTilt.sum3_le fun j => (sq_abs _).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) (he i j) 2)
  exact (PrefixTilt.sum3_le hh).trans_eq (by ring)

end Curvature.Initial.HeatRecovery
