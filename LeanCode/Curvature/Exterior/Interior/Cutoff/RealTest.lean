import Curvature.Exterior.Interior.Basic
import Curvature.Analysis.CalderonZygmund.Localization
import Curvature.Extension.Ball.Density.SmoothBounds

/-!
# Calderón–Zygmund on a real compact test

For `st:fd094-1:schauder-step` the real inclusion preserves the
ordered Euclidean length of the Hessian. The compact test estimate
passes to restricted measure with the same multiplier constant.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.Interior.Cutoff

open Einstein (Mat)
open Elliptic
open Extension.Ball.Density (D₂ D₂_continuous D₂_compact D₂_zero Hessian H_apply)
open Sobolev (axis)

abbrev Array₂ := Hessian 3 ℝ

def tr : Array₂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun T => ∑ i, T i i
    map_add' := by intros; simp [Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.mul_sum] }

theorem contract_le (A : Mat 3) (T : Array₂) :
    ‖∑ i, ∑ j, A i j * T i j‖ ≤ ‖A‖ * ‖T‖ := by
  have he : ‖Matrix.of (fun i j => T i j)‖ = ‖T‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [CZ.matrix_sq,Matrix.of_apply,Sobolev.gradient_norm_sq]
  exact (CZ.contract_le A (Matrix.of fun i j => T i j)).trans_eq (congrArg (‖A‖ * ·) he)

theorem trace_bound (T : Array₂) : ‖tr T‖ ≤ √3 * ‖T‖ := by
  have he : ‖(1 : Mat 3)‖ = √3 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [frobenius_norm_sq,Real.sq_sqrt (by norm_num)]
    simp [Matrix.one_apply]
  change ‖∑ i, T i i‖ ≤ _
  simpa only [he,Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true] using contract_le (1 : Mat 3) T

variable {v : Space → ℝ} {p s : ℝ}

private theorem complexD (hv : ContDiff ℝ ∞ v) (i : Fin 3) :
    CZ.D i (Complex.ofRealCLM ∘ v) = Complex.ofRealCLM ∘ CZ.D i v := by
  funext x
  rw [CZ.D,(Complex.ofRealCLM.hasFDerivAt.comp x
    (hv.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

private theorem complex_entry (hv : ContDiff ℝ ∞ v) (i j : Fin 3) (x : Space) :
    CZ.D i (CZ.D j (Complex.ofRealCLM ∘ v)) x = (D₂ v x i j : ℂ) := by
  rw [complexD hv,complexD (CZ.D_smooth j hv),Function.comp_apply]
  exact congrArg Complex.ofRealCLM (H_apply hv.contDiffAt (axis i) (axis j))

private theorem complex_norm (hv : ContDiff ℝ ∞ v) (x : Space) :
    ‖CZ.hessian (Complex.ofRealCLM ∘ v) x‖ = ‖D₂ v x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [CZ.hessian,CZ.pack_sq,complex_entry hv,Complex.norm_real,Sobolev.gradient_norm_sq]

private theorem complex_trace (hv : ContDiff ℝ ∞ v) (x : Space) :
    ‖CZ.laplacian (Complex.ofRealCLM ∘ v) x‖ = ‖tr (D₂ v x)‖ := by
  change ‖∑ i, CZ.D i (CZ.D i (Complex.ofRealCLM ∘ v)) x‖ = ‖∑ i, D₂ v x i i‖
  simp only [complex_entry hv,← Complex.ofReal_sum,Complex.norm_real]

theorem real_test (hp : 1 < p) (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v)
    (hs : tsupport v ⊆ O s) :
    (eLpNorm (D₂ v) (ENNReal.ofReal p) (μ s)).toReal ≤ CZ.C p * U s p (tr ∘ D₂ v) := by
  have h := CZ.euclidean_W2p hp (Complex.ofRealCLM.contDiff.comp hv)
    (hk.comp_left (g := Complex.ofRealCLM) (map_zero _))
  have hd : eLpNorm (CZ.hessian (Complex.ofRealCLM ∘ v)) (ENNReal.ofReal p) volume =
      eLpNorm (D₂ v) (ENNReal.ofReal p) volume :=
    eLpNorm_congr_norm_ae (.of_forall (complex_norm hv))
  have ht : eLpNorm (CZ.laplacian (Complex.ofRealCLM ∘ v)) (ENNReal.ofReal p) volume =
      eLpNorm (tr ∘ D₂ v) (ENNReal.ofReal p) (μ s) := by
    have he : (O s).indicator (tr ∘ D₂ v) = tr ∘ D₂ v := by
      funext y
      by_cases hy : y ∈ O s
      · exact indicator_of_mem hy _
      rw [indicator_of_notMem hy,Function.comp_apply,
        D₂_zero (notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (hs h))),map_zero]
    rw [μ,← eLpNorm_indicator_eq_eLpNorm_restrict (show MeasurableSet (O s) from measurableSet_ball),
      he]
    exact eLpNorm_congr_norm_ae (.of_forall (complex_trace hv))
  rw [hd,ht] at h
  have hm : MemLp (tr ∘ D₂ v) (ENNReal.ofReal p) (μ s) :=
    ((tr.continuous.comp (D₂_continuous hv)).memLp_of_hasCompactSupport (μ := volume)
      ((D₂_compact hk).comp_left (g := tr) (map_zero _))).mono_measure Measure.restrict_le_self
  have hl := (eLpNorm_mono_measure (D₂ v) (show μ s ≤ volume from Measure.restrict_le_self)).trans h
  have hc := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm.2.ne) hl
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (zero_le_one.trans (CZ.one_le_C p))] at hc

end Curvature.Exterior.Interior.Cutoff
