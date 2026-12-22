import Curvature.Exterior.GraphJets.Differentiated.Words

/-!
# Collecting the highest derivatives of a graph

For `st:fd094-1:graph-jets`, remove the first two letters of each
ordered coordinate word. The corresponding entry is in the Hessian
of the differentiated unknown for the remaining word.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Exterior.GraphJets

open Interior (Space O μ)
open Extension.Ball.Density (D₂ H_apply)
open Sobolev (axis)
open Graph.JetBound (finite)

variable {q : ℕ} {r b : ℝ} {v : Space → ℝ}

private theorem component (hv : ContDiffOn ℝ ∞ v (O r)) {z : Space} (hz : z ∈ O r)
    (σ : Fin (q+2) → Fin 3) :
    iteratedFDeriv ℝ (q+2) v z (axis ∘ σ) =
      D₂ (word (Fin.tail (Fin.tail σ)) v) z (σ 0) (Fin.tail σ 0) := by
  have hd := (word_smooth isOpen_ball hv (Fin.tail (Fin.tail σ))).contDiffAt
    (isOpen_ball.mem_nhds hz)
  rw [← word_eval isOpen_ball hv hz σ,word,List.ofFn_succ,List.ofFn_succ]
  exact H_apply hd (axis (σ 0)) (axis (Fin.tail σ 0))

theorem collect_top (hv : ContDiffOn ℝ ∞ v (O r)) (hb : 0 ≤ b)
    (h : ∀ σ : Fin q → Fin 3, eLpNorm (D₂ (word σ v)) 6 (μ r) ≤ ENNReal.ofReal b) :
    MemLp (iteratedFDeriv ℝ (q+2) v) 6 (μ r) ∧
      (eLpNorm (iteratedFDeriv ℝ (q+2) v) 6 (μ r)).toReal ≤ 3^(q+2) * b := by
  let F (σ : Fin (q+2) → Fin 3) (z : Space) := ‖D₂ (word (Fin.tail (Fin.tail σ)) v) z‖
  have hm (σ) : AEStronglyMeasurable (F σ) (μ r) :=
    (hessian_smooth isOpen_ball (word_smooth isOpen_ball hv
      (Fin.tail (Fin.tail σ)))).continuousOn.norm.aestronglyMeasurable measurableSet_ball
  have he : eLpNorm (iteratedFDeriv ℝ (q+2) v) 6 (μ r) ≤ ENNReal.ofReal (3^(q+2) * b) := by
    refine le_trans (b := eLpNorm (∑ σ, F σ) 6 (μ r)) (eLpNorm_mono_ae_real ?_) ?_
    · filter_upwards [ae_restrict_mem (show MeasurableSet (O r) from measurableSet_ball)]
        with z hz
      rw [Finset.sum_apply]
      refine (Sobolev.opNorm_le_sum_coords _).trans (Finset.sum_le_sum fun σ _ => ?_)
      rw [component hv hz σ]
      exact (PiLp.norm_apply_le _ _).trans (PiLp.norm_apply_le _ _)
    · refine (eLpNorm_sum_le (fun σ _ => hm σ) (by norm_num : (1:ℝ≥0∞) ≤ 6)).trans ?_
      calc
        _ ≤ ∑ _σ : Fin (q+2) → Fin 3, ENNReal.ofReal b := by
          refine Finset.sum_le_sum fun σ _ => ?_
          unfold F
          rw [eLpNorm_norm]
          exact h _
        _ = _ := by
          rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
            Fintype.card_fin,nsmul_eq_mul,← ENNReal.ofReal_natCast]
          push_cast
          rw [ENNReal.ofReal_mul (by positivity)]
  have hc : ContinuousOn (iteratedFDeriv ℝ (q+2) v) (O r) :=
    fun _ hz => ((hv.contDiffAt (isOpen_ball.mem_nhds hz)).continuousAt_iteratedFDeriv
      (finite _)).continuousWithinAt
  exact ⟨⟨hc.aestronglyMeasurable measurableSet_ball,he.trans_lt ENNReal.ofReal_lt_top⟩,
    ENNReal.toReal_le_of_le_ofReal (by positivity) he⟩

end Curvature.Exterior.GraphJets
