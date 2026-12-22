import Curvature.Graph.TensorJets.Contractions

/-!
# A linear estimate for homogeneous metric contractions

For `st:fd094-1:curvature`, the coefficient generators have order
zero and contribute no amplitude. A positive-order product retains
one factor of the amplitude. In a product of two positive orders the
other factor costs at most the prescribed amplitude bound.
-/

open Set
noncomputable section

namespace Curvature.Exterior.CurvatureModel

open Graph.TensorJets (Family Formula jet)

private def weight (n : ℕ) (a : ℝ) := if n = 0 then 1 else a

private theorem nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ weight n a := by
  unfold weight
  split <;> positivity

private theorem product {a A : ℝ} (ha : 0 ≤ a) (hA : a ≤ A) (n m : ℕ) :
    weight n a * weight m a ≤ (1+|A|) * weight (n+m) a := by
  have hl : 1 ≤ 1 + |A| := le_add_of_nonneg_right (abs_nonneg _)
  have hu : a ≤ 1 + |A| :=
    hA.trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
  by_cases hn : n = 0
  · rw [hn,show weight 0 a = 1 from rfl,one_mul,zero_add]
    exact le_mul_of_one_le_left (nonneg ha _) hl
  by_cases hm : m = 0
  · rw [hm,show weight 0 a = 1 from rfl,mul_one,add_zero]
    exact le_mul_of_one_le_left (nonneg ha _) hl
  simp only [weight,if_neg hn,if_neg hm,if_neg (show n+m ≠ 0 by omega)]
  exact mul_le_mul_of_nonneg_right hu ha

variable {V W Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n m : ℕ} {a A B C D : ℝ}

private theorem bilinear (L : V →L[ℝ] W →L[ℝ] Y) {v : V} {w : W}
    (ha : 0 ≤ a) (hA : a ≤ A) (hc : 0 < C) (hd : 0 < D)
    (hv : ‖v‖ ≤ C * weight n a) (hw : ‖w‖ ≤ D * weight m a) :
    ‖L v w‖ ≤ (1 + ‖L‖) * C * D * (1 + |A|) * weight (n+m) a := by
  calc
    _ ≤ ‖L‖ * ‖v‖ * ‖w‖ := (L v).le_of_opNorm_le (L.le_opNorm v) w
    _ ≤ (1 + ‖L‖) * (C * weight n a) * (D * weight m a) := by
      have := nonneg ha n
      exact mul_le_mul (mul_le_mul (le_add_of_nonneg_left zero_le_one) hv
        (norm_nonneg _) (by positivity)) hw (norm_nonneg _) (by positivity)
    _ = (1 + ‖L‖) * C * D * (weight n a * weight m a) := by ring
    _ ≤ _ := by
      rw [mul_assoc ((1 + ‖L‖) * C * D)]
      exact mul_le_mul_of_nonneg_left (product ha hA n m) (by positivity)

private theorem uniform {F : Family V} (h : Formula n F) (A B : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {g U}, Chart.IsMetricOn g U → ∀ z ∈ U, ∀ a : ℝ,
      0 ≤ a → a ≤ A → ‖g z‖ ≤ 2 → ‖(g z).inverse‖ ≤ 2 →
      (∀ l : List (Fin 4), 0 < l.length → l.length ≤ n → ‖jet l g z‖ ≤ B * a) →
      ‖F g z‖ ≤ K * weight n a := by
  induction h with
  | coord l =>
    cases l with
    | nil =>
      refine ⟨2,by norm_num,?_⟩
      intro g U _ z _ a _ _ hg _ _
      simpa only [weight,List.length_nil,if_true,mul_one,jet,List.map_nil,Sobolev.directional]
        using hg
    | cons i l =>
      refine ⟨1+|B|,by positivity,?_⟩
      intro g U _ z _ a ha _ _ _ hj
      refine (hj _ (by simp) le_rfl).trans ?_
      rw [weight,if_neg (by simp)]
      exact mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)) ha
  | inv =>
    refine ⟨2,by norm_num,?_⟩
    intro g U _ z _ a _ _ _ hi _
    rw [show weight 0 a = 1 from rfl,mul_one]
    exact hi
  | zero n =>
    refine ⟨1,one_pos,?_⟩
    intro g U _ z _ a ha _ _ _ _
    rw [norm_zero,one_mul]
    exact nonneg ha n
  | add _ _ h₁ h₂ =>
    obtain ⟨C,hc,H⟩ := h₁
    obtain ⟨D,hd,J⟩ := h₂
    refine ⟨C+D,by positivity,?_⟩
    intro g U hg z hz a ha hA hl hi hj
    rw [add_mul]
    exact (norm_add_le _ _).trans
      (add_le_add (H hg z hz a ha hA hl hi hj) (J hg z hz a ha hA hl hi hj))
  | map _ L ih =>
    obtain ⟨C,hc,H⟩ := ih
    refine ⟨(1+‖L‖)*C,by positivity,?_⟩
    intro g U hg z hz a ha hA hl hi hj
    rw [mul_assoc]
    exact (L.le_opNorm _).trans (mul_le_mul (le_add_of_nonneg_left zero_le_one)
      (H hg z hz a ha hA hl hi hj) (norm_nonneg _) (by positivity))
  | bilinear _ _ L h₁ h₂ =>
    obtain ⟨C,hc,H⟩ := h₁
    obtain ⟨D,hd,J⟩ := h₂
    refine ⟨(1+‖L‖)*C*D*(1+|A|),by positivity,?_⟩
    intro g U hg z hz a ha hA hl hi hj
    exact bilinear L ha hA hc hd
      (H hg z hz a ha hA hl hi (fun l hp he => hj l hp (he.trans (Nat.le_add_right _ _))))
      (J hg z hz a ha hA hl hi (fun l hp he => hj l hp (he.trans (Nat.le_add_left _ _))))
  | congr _ he ih =>
    obtain ⟨C,hc,H⟩ := ih
    refine ⟨C,hc,?_⟩
    intro g U hg z hz a ha hA hl hi hj
    rw [he hg z hz]
    exact H hg z hz a ha hA hl hi hj

theorem curvature_estimate (m : ℕ) (A B : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {g U}, Chart.IsMetricOn g U → ∀ z ∈ U, ∀ a : ℝ,
      0 ≤ a → a ≤ A → ‖g z‖ ≤ 2 → ‖(g z).inverse‖ ≤ 2 →
      (∀ l : List (Fin 4), 0 < l.length → l.length ≤ m+2 → ‖jet l g z‖ ≤ B * a) →
      ‖Chart.curvatureJet g m z‖ ≤ K * a := by
  obtain ⟨K,hK,h⟩ := uniform (Graph.TensorJets.curvatureJet m) A B
  refine ⟨K,hK,?_⟩
  intro g U hg z hz a ha hA hl hi hj
  have h' := h hg z hz a ha hA hl hi (fun l hp he => hj l hp (by omega))
  rwa [weight,if_neg (by omega)] at h'

end Curvature.Exterior.CurvatureModel
