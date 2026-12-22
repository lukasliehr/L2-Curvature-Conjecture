import Curvature.Exterior.GraphJets.Bounds.State

/-!
# Joint estimates for the two graph coefficients

For `st:fd094-1:graph-jets`, the complete first spacetime jet enters
the forcing linearly. Keep its amplitude through the bilinear product
rule. In the first derivative of the principal coefficient only the
derivative of the state is needed.
-/

open Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.GraphJets.Bounds

open Optical.JetProducts (jet jet_le term nonneg)

theorem first_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E} {u : E → F} {f : F → G} {W T : ℝ} (hf : ContDiffAt ℝ ∞ f (u x))
    (hu : ContDiffAt ℝ ∞ u x) (hb : jet 1 f (u x) ≤ W) (hd : ‖iteratedFDeriv ℝ 1 u x‖ ≤ T) :
    ‖fderiv ℝ (f ∘ u) x‖ ≤ W * T := by
  have h := (term (le_refl 1)).trans hb
  rw [norm_iteratedFDeriv_one] at hd h
  rw [fderiv_comp _ (hf.differentiableAt (by simp)) (hu.differentiableAt (by simp))]
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_mul h hd (norm_nonneg _) (nonneg.trans hb))

def cost (m : ℕ) (R B W : ℝ) :=
  compositionCost m R W + 2^m * compositionCost m R W * B

variable {m : ℕ} {R B W T a : ℝ}

theorem cost_pos (m : ℕ) (hR : 1 ≤ R) (hB : 1 ≤ B) (hW : 0 < W) : 0 < cost m R B W := by
  have := compositionCost_pos m hR hW
  unfold cost
  positivity

theorem applied {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {P : E → F} {Q : E → G} {z : E} {A : F → H} {J : F → G →L[ℝ] ℝ}
    (hm : 1 ≤ m) (hR : 1 ≤ R) (hB : 1 ≤ B) (hW : 0 < W) (hT : 0 ≤ T) (ha : 0 ≤ a)
    (hP : ContDiffAt ℝ ∞ P z) (hQ : ContDiffAt ℝ ∞ Q z)
    (hf : ContDiffAt ℝ ∞ A (P z)) (hg : ContDiffAt ℝ ∞ J (P z))
    (hA : jet m A (P z) ≤ W) (hJ : jet m J (P z) ≤ W)
    (hl : jet (m-1) P z ≤ R) (hh : jet m P z ≤ R * (1+T)) (hq : jet m Q z ≤ B*a) :
    jet m (A ∘ P) z ≤ cost m R B W * (1+T) ∧
      jet m (fun w => J (P w) (Q w)) z ≤ cost m R B W * a * (1+T) := by
  have hC := compositionCost_pos m hR hW
  unfold cost
  refine ⟨(top_composition hm hR hT hf hP hA hl hh).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)),?_⟩
  have h := top_composition hm hR hT hg hP hJ hl hh
  refine (jet_apply (L := J ∘ P) (hg.comp z hP) hQ m).trans ?_
  calc
    _ ≤ 2^m * (compositionCost m R W * (1+T)) * (B*a) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h (by positivity)) hq nonneg (by positivity)
    _ = (2^m * compositionCost m R W * B) * a * (1+T) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC.le) ha) (by positivity)

end Curvature.Exterior.GraphJets.Bounds
