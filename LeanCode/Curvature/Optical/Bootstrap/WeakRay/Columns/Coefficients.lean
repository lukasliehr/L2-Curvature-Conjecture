import Curvature.Optical.Bootstrap.WeakRay.Columns.Energy

/-!
# Coframe columns and their mixed derivative bounds

In `st:fd112-2:weak-ray` the components of a lowered coordinate
vector form a column of the inverse moving frame. Its spatial
derivatives are controlled by those of the frame. In time the
component derivative is the metric pairing of the covariant
derivative of the coordinate vector with a unit frame vector.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.Bootstrap.WeakRay.Columns

open Sharp (X time slab xt)
open Sharp.Frame (ListSpace basis)
open Sobolev (Gradient axis)
open Heat (Profiles)
open Planar (strip)
open SectionCurl.Commutator (D T Z D_time D_space)
open Massive.Correction.Bilinear (read read_apply norm_read)
open ParallelFrame (norm_two_le)

variable {C : Sharp.Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {z : PlaneEvent} (hz : z ∈ strip s) (a : Fin 2)

local notation "J" => Time.Domain.closedInterval A.duration

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

def coframe (z : PlaneEvent) : ListSpace 1 := WithLp.toLp 2 fun w => column A a (w 0) z

theorem coframe_smooth : ContDiffOn ℝ ∞ (coframe A a) (strip s) :=
  (contDiffOn_piLp 2).mpr fun w => column_smooth A a (w 0)

def width (K₀ : ℝ) :=
  2 * traceCost K₀ + 2 * planarCost K₀ + (2 * (4 * traceCost K₀ ^ 2)) * planarCost K₀

theorem width_pos (K₀ : ℝ) : 0 < width K₀ := by
  have ht := one_le_traceCost K₀
  have hp := one_le_planarCost K₀
  unfold width
  positivity

include hz

theorem coframe_le : ‖coframe A a z‖ ≤ width K₀ := by
  have ht := one_le_traceCost K₀
  have hp := one_le_planarCost K₀
  rw [← norm_read]
  refine (norm_two_le (zero_le_one.trans ht) ?_).trans ?_
  · intro i
    rw [Real.norm_eq_abs]
    exact A.assumptions.coefficient_bound hz a i
  unfold width
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem component (v : PlaneEvent) (i : Fin 2) :
    D J v (coframe A a) z ![i] = D J v (column A a i) z := by
  let L : ListSpace 1 →L[ℝ] ℝ := EuclideanSpace.proj ![i]
  have hd := ((coframe_smooth A a).differentiableOn (by simp) _ hz).hasFDerivWithinAt
  have hh := (L.hasFDerivAt.comp_hasFDerivWithinAt z hd).fderivWithin
    (ClosedData.unique A.duration _ hz)
  exact (DFunLike.congr_fun hh v).symm

theorem time_le :
    ‖D J T (coframe A a) z‖ ≤ 2 * ‖A.broad.coordTime a z‖ := by
  have hn : 0 ≤ A.broad.coordTime a z := A.broad.length_nonneg _ _
  rw [Real.norm_of_nonneg hn,← norm_read]
  refine norm_two_le hn fun i => ?_
  have hd := D_time («J» := J) (column_smooth A a i) hz
  have he := (A.broad.coeff_derivative hz.1 z.2 (basis a) i).derivWithin
    (uniqueDiffOn_Icc A.duration _ hz.1)
  have ht : D J T (column A a i) z =
      bilinear (A.broad.K z) (basis a) (A.broad.frame z.1 z.2 i) :=
    (hd.derivWithin (uniqueDiffOn_Icc A.duration _ hz.1)).symm.trans he
  rw [read_apply,component A hz,ht,← A.broad.A_apply hz,Real.norm_eq_abs]
  apply le_of_sq_le_sq _ hn
  rw [sq_abs,BroadFace.coordTime,A.broad.vector_sq,A.broad.Dt_Z hz]
  have ho := A.broad.evolution.orthogonal hz.1 z.2
  have hi : (A.broad.P z.1).g z.2 (A.broad.frame z.1 z.2 i) (A.broad.frame z.1 z.2 i) = 1 :=
    (ho i i).trans (if_pos rfl)
  exact (ho.cauchy (A.broad.A z (basis a)) (A.broad.frame z.1 z.2 i)).trans_eq
    ((congrArg (_ * ·) hi).trans (mul_one _))

theorem space_le (k : Fin 2) :
    ‖D J (Z (axis k)) (coframe A a) z‖ ≤
      2 * (4 * traceCost K₀ ^ 2) * ‖A.broad.frameSpatial z‖ := by
  rw [← norm_read,mul_assoc]
  refine norm_two_le (by positivity) fun i => ?_
  rw [read_apply,component A hz,D_space (column_smooth A a i) hz]
  have hh := A.assumptions.dual_gradient hz.1 z.2 a i
  rw [A.frameDerivative_eq hz.1] at hh
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_right hh (norm_nonneg (axis k))).trans_eq
      (by rw [Sobolev.norm_axis,mul_one]))

omit hz

theorem derivative_mixed {v : PlaneEvent} (hv : Direction v) :
    xt s 2 ⊤ (D J v (coframe A a)) ≤ ENNReal.ofReal (width K₀) := by
  have hp := one_le_planarCost K₀
  have ht := one_le_traceCost K₀
  have hb : A.broad.derivativeSize ≤ ENNReal.ofReal (planarCost K₀) :=
    A.broad.bounds.derivatives.trans (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right (zero_le_one.trans hp) A.input.size.2))
  unfold width
  rcases hv with rfl | ⟨i,rfl⟩
  · have hc : xt s 2 ⊤ (A.broad.coordTime a) ≤ ENNReal.ofReal (planarCost K₀) := by
      refine le_trans ?_ hb
      unfold BroadFace.derivativeSize
      refine le_trans ?_ le_add_self
      exact le_add_self.trans (Finset.single_le_sum
        (f := fun i => xt s 2 ⊤ (A.broad.coordGradient i) + xt s 2 ⊤ (A.broad.coordTime i))
        (fun _ _ => zero_le) (Finset.mem_univ a))
    refine (mixed_le 2 ⊤ (fun _ hm => time_le A hm a)).trans
      ((mul_le_mul_right hc _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_left (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))
  · have hc : xt s 2 ⊤ A.broad.frameSpatial ≤ ENNReal.ofReal (planarCost K₀) :=
      A.frame_mixed.trans (ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_right (zero_le_one.trans hp) A.input.size.2))
    refine (mixed_le 2 ⊤ (fun _ hm => space_le A hm a i)).trans
      ((mul_le_mul_right hc _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity))

end Curvature.Optical.Bootstrap.WeakRay.Columns
