import Curvature.Initial.Cap.Low
import Curvature.Initial.Inversion.Metric
import Curvature.Weighted.MetricGradients
import Curvature.WaveAtlas.Spatial.Counting

/-!
# First gradient arrays and weak representatives

For `st:physical-metric:word-transfer:normalized`, the weak
gradient in the weighted estimate represents the smooth Cartesian
gradient. In the unweighted norm the three terms of degree one
occur exactly once. No square-root loss is needed at first order.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.PhysicalTransfer
open Extension.Classical (X Sym eSym Matrix3 matrixField Choices Setup)
open Parabolic.Graph (Field)
open Sobolev (classicalGradient Gradient gradient_norm_sq axis S₃)
open Inversion (G defect n₀ n₁ N δ)
open Annulus (CutoffInput Parameters)
open Weighted (unweightedNorm weightedNorm)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : X → E}

theorem gradient_map (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] V)
    (x : X) (i : Fin 3) :
    classicalGradient (L ∘ f) x i = L (classicalGradient f x i) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp x
    (hf.differentiable (by simp) x).hasFDerivAt).fderiv (axis i)

theorem gradient_isometry (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] V)
    (hL : ∀ v, ‖L v‖ = ‖v‖) (x : X) :
    ‖classicalGradient (L ∘ f) x‖ = ‖classicalGradient f x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [gradient_norm_sq,gradient_norm_sq]
  simp only [gradient_map hf,hL]

variable [FiniteDimensional ℝ E]

theorem weak_gradient (hf : ContDiff ℝ ∞ f) :
    Weighted.gradient ⊤ f =ᵐ[volume] classicalGradient f := by
  have he (i : Fin 3) := WaveAtlas.Spatial.gradient_partial
    (U := ⊤) hf.contDiffOn 0 i
  simp only [zero_add,Weighted.derivative_zero,Weighted.vol_top] at he
  filter_upwards [ae_all_iff.mpr he] with x hx using PiLp.ext hx

theorem ordered_first (hf : ContDiff ℝ ∞ f) (p : ℝ≥0∞) :
    eLpNorm (classicalGradient f) p volume = eLpNorm (Weighted.ordered ⊤ 1 f) p volume := by
  rw [← eLpNorm_congr_ae (weak_gradient hf)]
  exact eLpNorm_congr_norm_ae (.of_forall fun x => Weighted.gradient_eq_ordered _ _ x)

theorem unweighted_first (hf : ContDiff ℝ ∞ f) :
    eLpNorm (classicalGradient f) 2 volume ≤ unweightedNorm ⊤ 2 f := by
  let e : Fin 3 ↪ Weighted.JetIndex 2 := by
    refine ⟨fun i => ⟨Mixed.unitIndex i,Weighted.mem_indices.mpr (by simp)⟩,?_⟩
    intro i j he
    have hh : Mixed.unitIndex i i = Mixed.unitIndex j i :=
      congrArg (fun a : Weighted.JetIndex 2 => a.val i) he
    by_contra hn
    simp [Mixed.unitIndex,hn] at hh
  have hh := WaveAtlas.Spatial.gradient_square (U := ⊤) hf.contDiffOn 0
  simp only [Weighted.derivative_zero,zero_add,Weighted.vol_top] at hh
  apply Weighted.le_of_sq_eNorm
  rw [Weighted.unweightedNorm_sq,Weighted.unweightedSq,Weighted.vol_top,hh]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.map e)))
  rw [Finset.sum_map]
  exact le_rfl

end Curvature.Initial.PhysicalTransfer
