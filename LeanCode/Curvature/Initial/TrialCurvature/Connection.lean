import Curvature.Initial.TrialCurvature.Calculus
import Curvature.Geometry.RicciCoordinates.Differentiate

/-!
# Horizontal derivatives of the ambient connection

The two terms in the derivative of the Christoffel symbols use
only the ordered second Cartesian derivative of the metric and
the square of its first derivative.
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

open ConnectionTrace (sum_bound matrix_entry inv_bound X_le)
open RicciCoordinates (Γ grad hess part)

theorem gamma_algebra {B : Mat 3} {H : RicciCoordinates.Jet 3} {a b : ℝ}
    (hB : ∀ i j, |B i j| ≤ a) (hH : ∀ i j k, |H i j k| ≤ b) (k i j : Fin 3) :
    |RicciCoordinates.G B H k i j| ≤ 9/2 * a * b := by
  have ha := (abs_nonneg _).trans (hB 0 0)
  have he (l : Fin 3) : |B k l * RicciCoordinates.L H i j l| ≤ a * (3*b) := by
    rw [abs_mul]
    refine mul_le_mul (hB k l) ?_ (abs_nonneg _) ha
    rw [RicciCoordinates.L]
    exact (abs_sub ..).trans ((add_le_add ((abs_add_le ..).trans
      (add_le_add (hH _ _ _) (hH _ _ _))) (hH _ _ _)).trans_eq (by ring))
  rw [RicciCoordinates.G,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact (mul_le_mul_of_nonneg_left (sum_bound he) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
    (by push_cast; ring)

theorem inv_derivative {B : Mat 3} {H : RicciCoordinates.Jet 3} {b : ℝ}
    (hB : ∀ i j, |B i j| ≤ 2) (hH : ∀ i j k, |H i j k| ≤ b) (p i j : Fin 3) :
    |RicciCoordinates.D B H p i j| ≤ 36 * b := by
  rw [RicciCoordinates.D_apply,abs_neg]
  have he (l m : Fin 3) : |B i m * H p m l * B l j| ≤ 2 * b * 2 := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (hB i m) (hH p m l) (abs_nonneg _) (by norm_num))
      (hB l j) (abs_nonneg _) (mul_nonneg (by norm_num) ((abs_nonneg _).trans (hH p m l)))
  exact (sum_bound fun l => sum_bound (he l)).trans_eq (by push_cast; ring)

theorem first_entry (g : Field) (x : Ambient) (i j k : Fin 3) :
    |grad g x i j k| ≤ partialLength g x :=
  ((matrix_entry _ _ _).trans (opNorm_le_frobenius _)).trans (Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun m => ‖grad g x m‖^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ _)))

theorem second_entry (g : Field) (x : Ambient) (i j k l : Fin 3) :
    |hess g x i j k l| ≤ secondPartialLength g x := by
  refine ((matrix_entry _ _ _).trans (opNorm_le_frobenius _)).trans (Real.le_sqrt_of_sq_le ?_)
  exact (Finset.single_le_sum (f := fun m => ‖hess g x i m‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)).trans
      (Finset.single_le_sum (f := fun r => ∑ m, ‖hess g x r m‖^2)
        (fun _ _ => by positivity) (Finset.mem_univ _))

variable (m : GraphMeasures.Data b g f dt)
include m

theorem metric_two : RicciCoordinates.Metric₂ g univ :=
  ⟨isOpen_univ,(m.metric.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffOn,
    fun x _ => Matrix.isHermitian_iff_isSymm.mp (m.definite x).isHermitian,
    fun x _ => (m.definite x).det_pos.ne'⟩

theorem connection_entry (x : Ambient) (l i j : Fin 3) :
    |Γ g l i j x| ≤ 9 * partialLength g x :=
  (ConnectionTrace.Γ_bound g x (m.definite x) (fun v => (m.bounds x v).1) l i j).trans_eq
    (by unfold partialLength; norm_num)

theorem connection_part (x : Ambient) (p l i j : Fin 3) :
    |part p (Γ g l i j) x| ≤ 162 * partialLength g x ^ 2 + 9 * secondPartialLength g x := by
  have hB (a b : Fin 3) : |(g x)⁻¹ a b| ≤ 2 :=
    (matrix_entry _ _ _).trans (inv_bound (m.definite _) (fun v => (m.bounds _ v).1))
  rw [(metric_two m).Γ_part (mem_univ x),RicciCoordinates.dG]
  refine (abs_add_le ..).trans ((add_le_add
    (gamma_algebra (inv_derivative hB (first_entry g x) p) (first_entry g x) _ _ _)
    (gamma_algebra hB (second_entry g x p) _ _ _)).trans_eq ?_)
  ring

theorem pull_entry {F : Ambient → ℝ} (hw : w ∈ box b) (i : Fin 2)
    (hd : DifferentiableAt ℝ F (Φ f w)) {a b' : ℝ} (ha : |F (Φ f w)| ≤ a)
    (hb : ∀ j, |fderiv ℝ F (Φ f w) (axis j)| ≤ b') :
    Jet i w (fun z => F (Φ f z)) a (6*b') := by
  have hs : ContDiff ℝ 1 (fun y => Φ f (w.1,y)) :=
    (Parabolic.Graph.pointMap.contDiff.comp
      (contDiff_id.prodMk (m.spatial hw.1))).of_le (by simp)
  have hh : HasLineDerivAt ℝ (fun y => Φ f (w.1,y)) (graphVector f w i) w.2 (axis i) := by
    have hu := (m.spatial hw.1).differentiable (by simp) w.2
    have ht := (Parabolic.Graph.pointMap.hasFDerivAt.comp w.2
      ((hasFDerivAt_id _).prodMk hu.hasFDerivAt)).hasLineDerivAt (axis i)
    change HasLineDerivAt ℝ _ (Parabolic.Graph.point (axis i) (slope f w i)) _ _
    rw [← m.gradient_eq hw.1 w.2]
    exact ht
  have hX := X_le (m.tilt _ hw) i
  have hφ := hs.differentiable one_ne_zero w.2
  have hd' : DifferentiableAt ℝ F ((fun y => Φ f (w.1,y)) w.2) := hd
  have hline := hφ.hasFDerivAt.hasLineDerivAt (axis i)
  have he := (hd'.hasFDerivAt.comp w.2 hφ.hasFDerivAt).hasLineDerivAt (axis i)
  rw [ContinuousLinearMap.comp_apply,hline.unique hh] at he
  refine Jet.of_line (hd'.comp w.2 hφ) he ha ?_
  conv_lhs => rw [← Sobolev.sum_coord_axis (graphVector f w i)]
  rw [map_sum]
  have hentry (j : Fin 3) :
      |fderiv ℝ F (Φ f w) (graphVector f w i j • axis j)| ≤ 2*b' := by
    rw [map_smul,smul_eq_mul,abs_mul]
    exact mul_le_mul ((PiLp.norm_apply_le _ _).trans hX) (hb j) (abs_nonneg _) (by norm_num)
  exact (sum_bound hentry).trans_eq (by push_cast; ring)

omit m in
theorem line_graph (P : Prefix b f dt) (hw : w ∈ box b) (i : Fin 2) :
    HasLineDerivAt ℝ (fun y => Φ f (w.1,y)) (graphVector f w i) w.2 (axis i) :=
  P.spatial_regular.graph_derivative hw.1 w.2 i

theorem connection_jet (c : ℝ) (k : Field) (hw : w ∈ box b) (i : Fin 2) (l j n : Fin 3) :
    Jet i w (fun z => Γ g l j n (Φ f z)) (9 * lowerOrder c g k f dt w)
      (1026 * forcing c g k f dt w) := by
  have hp := (lower_terms c g k f dt w).2.2.1
  obtain ⟨_,_,hd,_,_,hr⟩ := forcing_terms c g k f dt w
  have hh := ((metric_two m).Γ_regular l j n).differentiableOn one_ne_zero
  have hc := (differentiableOn_univ.mp hh) (Φ f w)
  refine (pull_entry m hw i hc (connection_entry m _ l j n)
    (fun a => connection_part m _ a l j n)).mono (by linarith) ?_
  linarith only [hd,hr,pow_le_pow_left₀ (show 0 ≤ partialLength g (Φ f w) from Real.sqrt_nonneg _)
    hp 2]

end Curvature.Initial.TrialCurvature
