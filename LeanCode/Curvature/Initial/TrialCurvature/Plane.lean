import Curvature.Initial.TrialCurvature.Mean

/-!
# Elliptic estimate for the height on a fixed slice

Use the resolved identity Hess f = −W θ − C before differentiating.
The only top-order perturbation of the Euclidean Laplacian is then
the inverse-metric defect contracted against Hess f. All lower
derivatives have no loss in the trial parameter.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.TrialCurvature
open Parabolic.Graph (Field Ambient Label Plane Φ speed labels weight hessian spatial slope
  metric X tangent theta mean)
open Continuity (times box region bulk leafSup Prefix gradLength tangentLength thetaLength
  ricciLength tensorLength derivativeLength)
open SpatialBounds (thetaSize D2aLength partialLength)
open NormalizedPrefix (secondPartialLength)
open GraphExtension (plus U)
open RicciCoordinates (Mat form field)
open FirstOrder (stripVolume)
open Sobolev (axis)
open Local (rotate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {C ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

variable (h : GraphExtension.Chart g k b c (plus f))
    (P : Prefix b f dt) (he : EqOn (speed (plus f)) dt (box b))
    (m : GraphMeasures.Data b g f dt)
local notation "p" => Φ f w
local notation "θ" => thetaSize P.cap g f dt
local notation "δ" => gradLength P.cap g f dt
local notation "A" => IncomingCoefficients.A g f
local notation "Z" => lowerOrder P.cap g k f dt
local notation "R" => forcing P.cap g k f dt

local notation "N" => Parabolic.Graph.normal g f

include m

theorem hessian_smooth (hw : w ∈ box b) (j r : Fin 2) :
    ContDiff ℝ ∞ (fun y => hessian f (w.1,y) j r) := by
  have hc := (Continuity.smooth_spatial m.span
    (Continuity.smooth_spatial m.span m.smooth r).1 j).1
  exact contDiffOn_univ.mp (hc.comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ _ => ⟨hw.1,trivial⟩))

omit m in
theorem resolved (P : Prefix b f dt) (m : GraphMeasures.Data b g f dt)
    (hw : w ∈ box b) (j r : Fin 2) :
    hessian f w j r = -weight g f w * theta g f w j r - correction g f w j r :=
  ConnectionTrace.resolved P.spatial_regular hw m.metric m.definite j r

include P

theorem laplace_eq (hw : w ∈ box b) :
    laplace f w = -(weight g f w * mean g f w) -
      (∑ j, ∑ r, (metric g f w)⁻¹ j r * correction g f w j r) -
      (∑ j, ∑ r, A w j r * hessian f w j r) := by
  have ht : ∑ j, ∑ r, (metric g f w)⁻¹ j r * hessian f w j r =
      -(weight g f w * mean g f w) -
      (∑ j, ∑ r, (metric g f w)⁻¹ j r * correction g f w j r) := by
    rw [mean,Parabolic.Graph.trace]
    simp only [Finset.mul_sum,← Finset.sum_neg_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
    rw [resolved P m hw]
    ring
  rw [← ht,← Finset.sum_sub_distrib]
  unfold laplace
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  simp_rw [IncomingCoefficients.A,Matrix.sub_apply,← sub_mul,sub_sub_cancel]
  simp [Matrix.one_apply]

include h

theorem hessian_jet (hw : w ∈ box b) (i j r : Fin 2) :
    Jet i w (fun z => hessian f z j r) (1296 * Z w) (thirdSize f w) :=
  ⟨(hessian_smooth m hw _ _).differentiable (by simp) w.2,
    height_entry h P m hw j r,third_bound f w i j r⟩

theorem laplace_derivative (hw : w ∈ box b) (i : Fin 2) :
    spatial i (laplace f) w = ∑ j, third f w i j j := by
  have hj (j : Fin 2) := hessian_jet h P m hw i j j
  have hh := Jet.sum (Y := fun j z => hessian f z j j) hj
  unfold laplace
  erw [hh.formula,fderiv_fun_sum (fun j _ => (hj j).diff),sum_apply]
  exact Finset.sum_congr rfl fun j _ => (hj j).formula.symm

include he

theorem laplace_point
    (heq : ∀ z ∈ box b, mean g f z - form (k (Φ f z)) (N z) (N z) =
      1 - Continuity.a g f dt z)
    (hw : w ∈ box b) (i : Fin 2) :
    |∑ j, third f w i j j| ≤ 100000000 * R w + 4 * ‖A w‖ * thirdSize f w := by
  have hwH := ((weight_jet h P he m hw i).mul (mean_jet h P he m heq hw i)).neg
  have hc := Jet.sum (Y := fun j z => ∑ r, (metric g f z)⁻¹ j r * correction g f z j r)
    fun j => Jet.sum (Y := fun r z => (metric g f z)⁻¹ j r * correction g f z j r)
      fun r => (inverse_jet m P.cap k hw i j r).mul (correction_jet h P m hw i j r)
  have ha := Jet.sum (Y := fun j z => ∑ r, A z j r * hessian f z j r)
    fun j => Jet.sum (Y := fun r z => A z j r * hessian f z j r)
      fun r => (A_jet m P.cap k hw i j r).mul (hessian_jet h P m hw i j r)
  have hd := ((hwH.sub hc).sub ha).congr (G := laplace f) fun y =>
    (laplace_eq P m (show (w.1,y) ∈ box b from ⟨hw.1,trivial⟩)).symm
  rw [← laplace_derivative h P m hw]
  refine hd.bound.trans ?_
  push_cast
  linarith only [(forcing_terms P.cap g k f dt w).2.2.2.2.2,forcing_nonneg P.cap g k f dt w]

theorem laplace_bound
    (heq : ∀ z ∈ box b, mean g f z - form (k (Φ f z)) (N z) (N z) =
      1 - Continuity.a g f dt z) (hw : w ∈ box b) :
    laplaceSize f w ≤ 200000000 * R w + 8 * ‖A w‖ * thirdSize f w := by
  have hp := forcing_nonneg P.cap g k f dt w
  have ht : 0 ≤ thirdSize f w := Real.sqrt_nonneg _
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (ConnectionTrace.square_sum (laplace_point h P he m heq hw)).trans ?_⟩
  push_cast
  nlinarith only [sq_nonneg (100000000 * R w + 4 * ‖A w‖ * thirdSize f w)]

end Curvature.Initial.TrialCurvature
