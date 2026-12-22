import Curvature.Initial.SelectedCartesian.Frame
import Curvature.Initial.NormalLapseEstimate.Ambient

/-!
# Differentiating the Cartesian connection

Resolve the first two arguments on coordinate axes. Keeping one
variable slot gives a common bound for the connection and its
directional derivative in terms of the two Euclidean arrays.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedCartesian
open Annulus (CutoffInput Parameters)
open Extension.Classical (Choices Setup)
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Γ grad form field)
open Sobolev (classicalGradient Gradient axis)
open PacketInput (H2real)
open DiagonalCaps (H1real)
open ForcedStrip (Low)
open Continuity (frame length dV)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Choices} {S : Setup c} {p : Parameters S} {C Cm : ℝ} {D : CutoffInput p}
    {u : Inversion.Seed}
local notation "ε" => D.d.η.toReal
variable (r : Bounds.Regular D.g u) (w : Sphere)
local notation "M" => r.cartesian
local notation "V" => r.N w
local notation "Y" => r.cartesian.nabla V
local notation "F" => firstLength M V
local notation "Z" => secondLength M V
local notation "L" => Low.symbolLength D.g
local notation "T" => Low.symbols D.g

theorem christ_smooth : ContDiff ℝ (∞:ℕ∞ω) r.cartesian.Γ :=
  contDiffOn_univ.mp (Local.of_radius D.graph_data).patch.chart.smooth_christoffel

theorem gamma_axis (x : Ambient) (i j k : Fin 3) :
    r.cartesian.Γ x (axis i) (axis j) k = T x (k,i,j) :=
  (RicciCoordinates.Γ_chart r.cartesian.metric₂ r.metric.smooth.contDiffOn (mem_univ x) k i j).symm

theorem gamma (x : Ambient) (i : Fin 3) (z : Ambient) :
    ‖r.cartesian.Γ x (axis i) z‖ ≤ 9 * L x * ‖z‖ := by
  refine (on_axes (r.cartesian.Γ x (axis i)) (B := 3 * L x) (fun j => ?_) z).trans_eq (by ring)
  refine sum3 _ (fun k => ?_)
  rw [gamma_axis r]
  exact PiLp.norm_apply_le (T x) (k,i,j)

theorem gamma_deriv (x : Ambient) (a i : Fin 3) (z : Ambient) :
    ‖fderiv ℝ r.cartesian.Γ x (axis a) (axis i) z‖ ≤ 9 * ‖classicalGradient T x‖ * ‖z‖ := by
  refine (on_axes (fderiv ℝ r.cartesian.Γ x (axis a) (axis i)) (B := 3 * ‖classicalGradient T x‖) (fun j => ?_) z).trans_eq (by ring)
  refine sum3 _ (fun k => ?_)
  let A : (Ambient →L[ℝ] Ambient →L[ℝ] Ambient) →L[ℝ] ℝ :=
    (EuclideanSpace.proj k).comp ((ContinuousLinearMap.apply ℝ Ambient (axis j)).comp
      (ContinuousLinearMap.apply ℝ (Ambient →L[ℝ] Ambient) (axis i)))
  let B : Low.Symbols →L[ℝ] ℝ := EuclideanSpace.proj (k,i,j)
  have he : A ∘ r.cartesian.Γ = B ∘ T := funext fun y => gamma_axis r y i j k
  have ha := A.hasFDerivAt.comp x ((christ_smooth r).differentiable (by simp) x).hasFDerivAt
  have hb := B.hasFDerivAt.comp x
    ((AuxiliaryMetric.symbols_smooth D).differentiable (by simp) x).hasFDerivAt
  change HasFDerivAt (A ∘ r.cartesian.Γ) _ x at ha
  rw [he] at ha
  exact (congrArg norm (DFunLike.congr_fun (ha.unique hb) (axis a))).trans_le
    ((PiLp.norm_apply_le (fderiv ℝ T x (axis a)) (k,i,j)).trans
      (PiLp.norm_apply_le (classicalGradient T x) a))

theorem nabla_smooth : ContDiff ℝ (∞:ℕ∞ω) Y := by
  have hv := normal_smooth r w
  refine contDiffOn_univ.mp (contDiffOn_clm_apply.mpr fun y => ?_)
  exact (((hv.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).clm_apply
    (contDiff_const (c := y))).add
      (((christ_smooth r).clm_apply (contDiff_const (c := y))).clm_apply hv)).contDiffOn

theorem first_continuous : Continuous F := by
  have hf := NormalLapseEstimate.frame_continuous (Local.of_radius D.graph_data)
  have hg := (contDiffOn_univ.mp r.cartesian.dot_regular).continuous
  have hy := (nabla_smooth r w).continuous
  refine Continuous.sqrt (continuous_finsetSum _ fun i _ => Continuous.pow ?_ 2)
  exact ((hg.clm_apply (hy.clm_apply (hf i))).clm_apply (hy.clm_apply (hf i))).sqrt

theorem second_continuous : Continuous Z := by
  have hf := NormalLapseEstimate.frame_continuous (Local.of_radius D.graph_data)
  have hg := (contDiffOn_univ.mp r.cartesian.dot_regular).continuous
  have hy := (nabla_smooth r w).continuous
  have hd := (nabla_smooth r w).continuous_fderiv (by simp)
  have hc := (christ_smooth r).continuous
  have hh (i j : Fin 3) : Continuous (fun x => second M V x
      (frame (D.g x) i) (frame (D.g x) j)) :=
    (((hd.clm_apply (hf i)).clm_apply (hf j)).add
      ((hc.clm_apply (hf i)).clm_apply (hy.clm_apply (hf j)))).sub
        (hy.clm_apply ((hc.clm_apply (hf i)).clm_apply (hf j)))
  refine Continuous.sqrt (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    Continuous.pow ?_ 2)
  exact ((hg.clm_apply (hh i j)).clm_apply (hh i j)).sqrt

end Curvature.Initial.SelectedCartesian
