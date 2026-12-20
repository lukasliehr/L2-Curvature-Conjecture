import Curvature.Extension.Classical.Interior.Basic
import Curvature.Extension.Classical.Agreement.Local
import Curvature.Calculus.Composition

/-!
# Projection on a compact set of elliptic metric values

The correction values stay in a compact convex set. The trace projection
is smooth near each of its points, including the origin of the correction
space. This gives bounds on all derivatives of the outer map.
-/

noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius

namespace Curvature.Extension.Classical.Interior.Holder

def upper : CorrectionValue →L[ℝ] Sym := WithLp.fstL 2 ℝ Sym Sym0

def lower : CorrectionValue →L[ℝ] Sym :=
  includeSym0.comp (WithLp.sndL 2 ℝ Sym Sym0)

def asMatrix : Sym →L[ℝ] Matrix3 :=
  entries.toLinearMap.toContinuousLinearMap.comp Sym.subtypeL

def metricAt (z : CorrectionValue) : Matrix3 := 1 + asMatrix (upper z)

def projectAt (z : CorrectionValue) : MatArray :=
  entries.symm (project (metricAt z) (asMatrix (lower z)))

theorem metricAt_smooth : ContDiff ℝ ∞ metricAt :=
  contDiff_const.add (asMatrix.contDiff.comp upper.contDiff)

def ellipticValues (B : ℝ) : Set CorrectionValue :=
  closedBall 0 B ∩ {z | ∀ w : X, (1/2:ℝ) * ‖w‖ ^ 2 ≤ w.ofLp ⬝ᵥ (metricAt z).mulVec w.ofLp}

theorem elliptic_compact (B : ℝ) : IsCompact (ellipticValues B) := by
  apply (isCompact_closedBall _ _).inter_right
  rw [setOf_forall]
  refine isClosed_iInter fun w ↦ isClosed_le continuous_const ?_
  exact continuous_const.dotProduct (metricAt_smooth.continuous.matrix_mulVec continuous_const)

theorem elliptic_convex (B : ℝ) : Convex ℝ (ellipticValues B) := by
  apply (convex_closedBall _ _).inter
  intro u hu v hv a b ha hb he w
  have hh : metricAt (a • u + b • v) = a • metricAt u + b • metricAt v := by
    simp only [metricAt, map_add, map_smul, smul_add]
    rw [add_add_add_comm, ← add_smul, he, one_smul]
  rw [hh, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h := add_le_add (mul_le_mul_of_nonneg_left (hu w) ha)
    (mul_le_mul_of_nonneg_left (hv w) hb)
  rwa [← add_mul, he, one_mul] at h

theorem elliptic_zero {B : ℝ} (hB : 0 ≤ B) : 0 ∈ ellipticValues B := by
  refine ⟨mem_closedBall_self hB, fun w ↦ ?_⟩
  have hw : w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  rw [metricAt, map_zero, map_zero, add_zero, Matrix.one_mulVec, hw]
  exact mul_le_of_le_one_left (sq_nonneg _) (by norm_num)

theorem metricAt_pos {B : ℝ} {z : CorrectionValue} (hz : z ∈ ellipticValues B) :
    (metricAt z).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · have hs : (metricAt z).IsSymm :=
      Matrix.isSymm_one.add ((mem_Sym _).mp (upper z).property)
    ext i j
    rw [Matrix.conjTranspose_apply, star_trivial, hs.apply j i]
  · intro v hv
    let w : X := WithLp.toLp 2 v
    have hw : w ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
    rw [star_trivial]
    exact lt_of_lt_of_le (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hw))) (hz.2 w)

theorem projectAt_smooth {B : ℝ} {z : CorrectionValue} (hz : z ∈ ellipticValues B) :
    ContDiffAt ℝ ∞ projectAt z := by
  have hi : IsUnit (metricAt z) :=
    (metricAt z).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (metricAt_pos hz).det_pos.ne')
  have hg := metricAt_smooth.contDiffAt (x := z)
  have hinv : ContDiffAt ℝ ∞ (fun w ↦ (metricAt w)⁻¹) z := by
    simp_rw [Matrix.nonsing_inv_eq_ringInverse]
    exact (contDiffAt_ringInverse ℝ hi.unit).comp z hg
  have hk : ContDiffAt ℝ ∞ (fun w ↦ asMatrix (lower w)) z :=
    (asMatrix.contDiff.comp lower.contDiff).contDiffAt
  have he : ContDiffAt ℝ ∞ (fun w ↦ ∑ i, ∑ j, (metricAt w)⁻¹ i j * asMatrix (lower w) i j) z :=
    ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
      ((matrixCoord i j).contDiff.contDiffAt.comp z hinv).mul
        ((matrixCoord i j).contDiff.contDiffAt.comp z hk)
  exact entries.symm.toLinearMap.toContinuousLinearMap.contDiff.contDiffAt.comp z
    (hk.sub (((contDiffAt_const (c := (1/3 : ℝ))).mul he).smul hg))

theorem projectAt_zero : projectAt 0 = 0 := by
  simp [projectAt, project]

theorem projected_eq (v : X → CorrectionValue) : projected v = projectAt ∘ v := rfl
theorem first_eq (v : X → CorrectionValue) : first v = upper ∘ v := rfl
theorem metricAt_eq (v : X → CorrectionValue) (x : X) : metricAt (v x) = metricValue v x := rfl

end Curvature.Extension.Classical.Interior.Holder
