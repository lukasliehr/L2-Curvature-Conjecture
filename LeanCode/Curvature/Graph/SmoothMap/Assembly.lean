import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth transfer from finitely many working charts

The assembly map uses the original linear selection. Its norm
estimate is applied to the sum of the chart norms, both for the
first derivative and for differences of first derivatives.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Graph.SmoothMap

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    {B : ι → Type*} [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)]
    (R : (∀ i, B i) →L[ℝ] F) (f : ∀ i, E → B i)
    {U : Set E} {C D : ℝ} {z w : E}

def assemble (z : E) := R (fun i => f i z)

theorem assemble_smooth (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) :
    ContDiffOn ℝ ∞ (assemble R f) U :=
  R.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hf)

omit [NormedSpace ℝ E] [Fintype ι] in
theorem assemble_zero (hf : ∀ i, f i 0 = 0) : assemble R f 0 = 0 := by
  rw [assemble,show (fun i => f i 0) = 0 from funext hf,map_zero]

theorem assemble_derivative (ho : IsOpen U) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hz : z ∈ U) (h : E) :
    fderiv ℝ (assemble R f) z h = R (fun i => fderiv ℝ (f i) z h) := by
  have hd (i) := ((hf i).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have he : HasFDerivAt (fun x i => f i x)
      (ContinuousLinearMap.pi (fun i => fderiv ℝ (f i) z)) z :=
    hasFDerivAt_pi.mpr fun i => (hd i).hasFDerivAt
  exact DFunLike.congr_fun (R.hasFDerivAt.comp z he).fderiv h

private theorem assembly_bound {v : ∀ i, B i} (hC : 0 ≤ C)
    (hR : ∀ x, ‖R x‖ ≤ C * ∑ i, ‖x i‖) {L : ℝ} (h : ∀ i, ‖v i‖ ≤ L) :
    ‖R v‖ ≤ C * Fintype.card ι * L := by
  refine (hR v).trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (s := Finset.univ) fun i _ => h i) hC).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

theorem assemble_bound (ho : IsOpen U) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hC : 0 ≤ C) (hR : ∀ x, ‖R x‖ ≤ C * ∑ i, ‖x i‖) (hD : 0 ≤ D)
    (hz : z ∈ U) (hb : ∀ i, ‖fderiv ℝ (f i) z‖ ≤ D) :
    ‖fderiv ℝ (assemble R f) z‖ ≤ C * Fintype.card ι * D := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [assemble_derivative R f ho hf hz,mul_assoc (C * _)]
  exact assembly_bound R hC hR fun i => (fderiv ℝ (f i) z).le_of_opNorm_le (hb i) h

theorem assemble_lipschitz (ho : IsOpen U) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hC : 0 ≤ C) (hR : ∀ x, ‖R x‖ ≤ C * ∑ i, ‖x i‖) (hD : 0 ≤ D)
    (hz : z ∈ U) (hw : w ∈ U)
    (hb : ∀ i, ‖fderiv ℝ (f i) z - fderiv ℝ (f i) w‖ ≤ D * ‖z-w‖) :
    ‖fderiv ℝ (assemble R f) z - fderiv ℝ (assemble R f) w‖ ≤
      C * Fintype.card ι * D * ‖z-w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [sub_apply,assemble_derivative R f ho hf hz,assemble_derivative R f ho hf hw,← map_sub,
    mul_assoc (C * _),mul_assoc (C * _)]
  exact assembly_bound R hC hR fun i =>
    (fderiv ℝ (f i) z - fderiv ℝ (f i) w).le_of_opNorm_le (hb i) h

end Curvature.Graph.SmoothMap
