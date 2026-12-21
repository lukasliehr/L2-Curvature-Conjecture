import Curvature.WaveAtlas.Spatial.Counting

/-!
# Translation and counting of spatial derivatives

Lemma 132.18 (`st:fd203-3:spatial`). The component integral identity
is `translate_integral`, and the two-sided squared estimate is `count`.
The corollaries below separate the value from the positive orders
and also work for zero truncation order or infinite norms.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.WaveAtlas.Spatial

open Weighted
open Sobolev (classicalGradient Gradient directional coordinateDirections axis)
open Mixed (unitIndex)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Region} {p : X} {f g : X → E}

theorem split_value (U : Region) (m : ℕ) (f : X → E) :
    unweightedNorm U (m+1) f ^ 2 = eLpNorm f 2 (vol U)^2 +
      ∑ b : JetIndex (m+1) with 1 ≤ degree b.val,
        eLpNorm (derivative U b.val f) 2 (vol U)^2 := by
  have he : Finset.univ.erase (zeroIndex (m+1)) =
      Finset.univ.filter (fun b : JetIndex (m+1) => 1 ≤ degree b.val) := by
    ext b
    simp only [Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_filter,true_and]
    rw [ne_eq,← Subtype.val_inj,zeroIndex_val,← degree_eq_zero]
    omega
  rw [unweightedNorm_sq,unweightedSq,← Finset.add_sum_erase Finset.univ _
    (Finset.mem_univ (zeroIndex (m+1))),he,zeroIndex_val,derivative_zero]

def gradientFactor (j : ℕ) := 2 * jetCount (j+1)

theorem gradientFactor_finite (j : ℕ) : gradientFactor j < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofNat_lt_top (jetCount_lt_top _)

variable [FiniteDimensional ℝ E]

theorem value (hf : ContDiffOn ℝ ∞ f U) (m : ℕ) :
    unweightedNorm U (m+1) f ≤ eLpNorm f 2 (vol U) + unweightedNorm U m (classicalGradient f) := by
  apply le_of_sq_eNorm
  rw [split_value]
  refine (add_le_add le_rfl (count hf m).1).trans ?_
  simpa only [ENNReal.rpow_two] using ENNReal.add_rpow_le_rpow_add
    (eLpNorm f 2 (vol U)) (unweightedNorm U m (classicalGradient f)) (by norm_num : (1:ℝ) ≤ 2)

theorem gradient (hf : ContDiffOn ℝ ∞ f U) (m : ℕ) :
    unweightedNorm U m (classicalGradient f) ≤ 2 * unweightedNorm U (m+1) f := by
  apply le_of_sq_eNorm
  rw [mul_pow,split_value]
  exact (count hf m).2.trans (mul_le_mul' (by norm_num : (3:ℝ≥0∞) ≤ 2^2) le_add_self)

theorem partial_le_gradient (hf : ContDiffOn ℝ ∞ f U) {j : ℕ} {α : Index}
    (hα : 0 < degree α) (hα' : degree α ≤ j+1) :
    eLpNorm (derivative U α f) 2 (vol U) ≤ unweightedNorm U j (classicalGradient f) := by
  apply le_of_sq_eNorm
  let b : JetIndex (j+1) := ⟨α,mem_indices.mpr hα'⟩
  exact (Finset.single_le_sum (f := fun b : JetIndex (j+1) =>
    eLpNorm (derivative U b.val f) 2 (vol U)^2) (fun _ _ => zero_le)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ b,hα⟩)).trans (count hf j).1

theorem gradient_le_of_partials (hf : ContDiffOn ℝ ∞ f U) {j : ℕ} {K : ℝ≥0∞}
    (h : ∀ α : JetIndex (j+1), 0 < degree α.val → eLpNorm (derivative U α.val f) 2 (vol U) ≤ K) :
    unweightedNorm U j (classicalGradient f) ≤ gradientFactor j * K := by
  apply le_of_sq_eNorm
  rw [gradientFactor,mul_assoc,mul_pow,mul_pow,jetCount,one_div,
    ← ENNReal.rpow_two (Fintype.card _ ^ (2⁻¹:ℝ)), ENNReal.rpow_inv_rpow two_ne_zero]
  refine (count hf j).2.trans (mul_le_mul' (by norm_num : (3:ℝ≥0∞) ≤ 2^2) ?_)
  refine (Finset.sum_le_sum (fun b hb => pow_le_pow_left₀ zero_le
    (h b (Finset.mem_filter.mp hb).2) 2)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_left (by exact_mod_cast Finset.card_filter_le Finset.univ _) _

theorem translated_count (hf : ContDiffOn ℝ ∞ f V) (hp : MapsTo (fun x => x+p) U V)
    (he : ∀ x ∈ U, g x = f (x+p)) (m : ℕ) :
    let S := ∑ b : JetIndex (m+1) with 1 ≤ degree b.val,
      eLpNorm (derivative U b.val g) 2 (vol U) ^ 2
    S ≤ unweightedNorm U m (classicalGradient g) ^ 2 ∧
      unweightedNorm U m (classicalGradient g) ^ 2 ≤ 3*S :=
  count (translated_smooth hf hp he) m

end Curvature.WaveAtlas.Spatial
