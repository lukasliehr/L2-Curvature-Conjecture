import Curvature.Extension.Classical.Free.Weight

/-!
# Ellipticity of the free metric

The H² estimate is for the Euclidean norm on the entire symmetric
array. Testing against the rank-one tensor of a vector yields the two
quadratic-form bounds of Lemma 42.4(2).
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace Matrix.Norms.Frobenius

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

def Elliptic (g : X → Sym) : Prop :=
  ∀ x (v : X), (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (matrixField g x).mulVec v.ofLp ∧
    v.ofLp ⬝ᵥ (matrixField g x).mulVec v.ofLp ≤ (3 / 2 : ℝ) * ‖v‖ ^ 2

theorem Elliptic.positive {g : X → Sym} (h : Elliptic g) : Positive (matrixField g) univ := by
  intro x _
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · have hs : (matrixField g x).IsSymm := (mem_Sym _).mp (g x).property
    ext i j
    rw [Matrix.conjTranspose_apply, star_trivial, hs.apply j i]
  · intro v hv
    let w : X := WithLp.toLp 2 v
    have hw : w ≠ 0 := fun h => hv (congrArg WithLp.ofLp h)
    rw [star_trivial]
    exact lt_of_lt_of_le (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hw))) (h x w).1

theorem matrix_form_bound (q : MatArray) (v : X) :
    |v.ofLp ⬝ᵥ (entries q).mulVec v.ofLp| ≤ ‖q‖ * ‖v‖ ^ 2 := by
  let T : MatArray := WithLp.toLp 2 fun ij => v ij.1 * v ij.2
  have hn : ‖T‖ = ‖v‖ ^ 2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp
    rw [matrix_length_sq, EuclideanSpace.real_norm_sq_eq, sq (∑ i, v.ofLp i ^ 2), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_pow _ _ 2
  have he : v.ofLp ⬝ᵥ (entries q).mulVec v.ofLp = ⟪q, T⟫ := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    change v i * (∑ j, q (i, j) * v j) = ∑ j, ⟪q (i, j), v i * v j⟫
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Real.inner_apply]; ring
  rw [he, ← hn]
  exact abs_real_inner_le_norm _ _

theorem elliptic_of_small {q : X → Sym} (h : ∀ x, ‖q x‖ ≤ 1 / 2) :
    Elliptic (fun x => eSym + q x) := by
  intro x v
  have he : matrixField (fun x => eSym + q x) x = 1 + entries (q x).val := by
    change entries (e + (q x).val) = _
    rw [map_add, entries_e]
  have hq := (matrix_form_bound (q x).val v).trans
    (mul_le_mul_of_nonneg_right (h x) (sq_nonneg _))
  have hv : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ => (sq _).symm
  rw [he, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, hv]
  exact ⟨by linarith [(abs_le.mp hq).1], by linarith [(abs_le.mp hq).2]⟩

theorem free_threshold (c : Choices) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ d : Data,
      unweightedNorm (B 1) 2 d.perturbation ≤ ENNReal.ofReal ε →
        ∀ x, ‖d.qFree c x‖ ≤ 1 / 2 := by
  obtain ⟨L, hL, hL'⟩ := Ball.all_orders.{0} c.width_range.1 c.width_range.2 2
  let S := 1 + C₂.toReal
  have hS : 0 < S := by unfold S; positivity
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let ε := min 1 (2 * S * L)⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε, hε, min_le_left _ _, fun d hd x => ?_⟩
  have hm := Ball.memSobolev_extend c.width_range.1 c.width_range.2 d.perturbation_data 2
  have hb : ‖d.qFree c x‖ₑ ≤ C₂ * unweightedNorm ⊤ 2 (d.qFree c) :=
    hm.continuous_two_bound (d.qFree_smooth c).continuous x
  have h₁ : C₂ ≤ ENNReal.ofReal S := by
    calc
      _ = ENNReal.ofReal C₂.toReal := (ENNReal.ofReal_toReal C₂_lt_top.ne).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)
  have h₂ : unweightedNorm ⊤ 2 (d.qFree c) ≤ ENNReal.ofReal L * ENNReal.ofReal ε :=
    (hL' _ d.perturbation_data).trans (mul_le_mul_right hd _)
  rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1/2), ofReal_norm]
  refine hb.trans ((mul_le_mul' h₁ h₂).trans ?_)
  rw [← ENNReal.ofReal_mul hL₀.le, ← ENNReal.ofReal_mul hS.le]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ S * (L * (2 * S * L)⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) hL₀.le) hS.le
    _ = _ := by field_simp

end Curvature.Extension.Classical
