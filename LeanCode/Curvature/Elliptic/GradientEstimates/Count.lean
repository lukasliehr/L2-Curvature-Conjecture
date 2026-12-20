import Curvature.Elliptic.SpatialLeibniz

/-!
# Counting terms in the global gradient estimates

Lemma 7.19, `st:elliptic:potential-window:gradient`. The top-order
derivatives of the gradient are indexed by multi-indices. Repeated
choices of the distinguished derivative can only enlarge the bound.
-/

open Finset
noncomputable section

namespace Curvature.Elliptic.GradientEstimates

open Sobolev Mixed
open Weighted (degree degree_step)

def layer (j : ℕ) : Finset (MultiIndex 3) := (indices 3 j).filter (fun α => degree α = j)

@[simp] theorem mem_layer {α : MultiIndex 3} {j : ℕ} : α ∈ layer j ↔ degree α = j := by
  simp only [layer,mem_filter,Weighted.mem_indices]
  omega

theorem layer_card (j : ℕ) : (layer j).card = (j+2).choose 2 := by
  let T := (range (j+1)).sigma fun i => range (i+1)
  have he : T.card = (j+2).choose 2 := by
    simpa [T,card_sigma] using Nat.sum_range_add_choose j 1
  rw [← he]
  exact card_bij (fun α _ => ⟨α 0 + α 1, α 0⟩) (by
    intro α hα
    simp only [mem_layer,degree,Fin.sum_univ_three] at hα
    simp only [T,mem_sigma,mem_range]
    omega) (by
    intro α hα β hβ h
    simp only [mem_layer,degree,Fin.sum_univ_three] at hα hβ
    have h₁ : α 0 + α 1 = β 0 + β 1 := congrArg Sigma.fst h
    have h₂ : α 0 = β 0 := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) h
    funext i
    fin_cases i <;> simp <;> omega) (by
    rintro ⟨a,b⟩ hp
    simp only [T,mem_sigma,mem_range] at hp
    refine ⟨![b,a-b,j-a],?_,?_⟩
    · simp [degree,Fin.sum_univ_three]
      omega
    · simp [Nat.add_sub_of_le (show b ≤ a by omega)])

theorem next_card (j : ℕ) : (layer (j+1)).card ≤ 3 * (j+2).choose 2 := by
  let T := (univ : Finset (Fin 3)) ×ˢ layer j
  have he : layer (j+1) ⊆ T.image (fun p => p.2 + unitIndex p.1) := by
    intro α
    induction α using index_induction with
    | base => simp
    | step β i _ =>
      intro hb
      rw [mem_layer,degree_step,Nat.add_right_cancel_iff] at hb
      exact mem_image.mpr ⟨(i,β),by simp [T,hb],rfl⟩
  exact (card_le_card he).trans (card_image_le.trans_eq (by simp [T,layer_card]))

theorem total_binomial (α : MultiIndex 3) :
    (∑ β ∈ subindices α, (binomial α β : ℝ)) = 2 ^ degree α := by
  induction α using index_induction with
  | base => simp
  | step α i ih =>
    have he := sum_binomial_step α i (fun _ _ => (1:ℝ))
    simp only [nsmul_eq_mul, mul_one, ← sum_mul, ih] at he
    rw [he,degree_step,pow_succ]
    ring

theorem nonzero_binomial (α : MultiIndex 3) :
    (∑ β ∈ (subindices α).erase 0, (binomial α β : ℝ)) = 2 ^ degree α - 1 := by
  rw [sum_erase_eq_sub (by simp : (0 : MultiIndex 3) ∈ subindices α), total_binomial]
  simp

/-- `constant a M (j+1)` is C_j in the manuscript. Thus the initial
value corresponds to the index -1. -/
def constant (a : ℝ) (M : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 =>
    (1 + 3 * ((j+2).choose 2 : ℝ) / a * (2 ^ (j+1) - 1) * M (j+1)) *
      constant a M j + 3 * ((j+2).choose 2 : ℝ) / a

def total (d : MultiIndex 3 → ℝ) (j : ℕ) := ∑ α ∈ indices 3 j, d α

theorem total_zero (d : MultiIndex 3 → ℝ) : total d 0 = d 0 := by
  have he : indices 3 0 = {0} := by
    ext α
    simp only [Weighted.mem_indices,nonpos_iff_eq_zero,Weighted.degree_eq_zero,mem_singleton]
  rw [total,he,sum_singleton]

theorem total_succ (d : MultiIndex 3 → ℝ) (j : ℕ) :
    total d (j+1) = total d j + ∑ α ∈ layer (j+1), d α := by
  have he : indices 3 (j+1) = indices 3 j ∪ layer (j+1) := by
    ext α
    rw [mem_union,mem_layer,Weighted.mem_indices,Weighted.mem_indices]
    omega
  have hd : Disjoint (indices 3 j) (layer (j+1)) := by
    rw [disjoint_left]
    intro α hα h
    rw [Weighted.mem_indices] at hα
    rw [mem_layer] at h
    omega
  rw [total,he,sum_union hd]
  rfl

theorem recurrence {d : MultiIndex 3 → ℝ} {M : ℕ → ℝ} {a R : ℝ} {j : ℕ}
    (ha : 0 < a) (hR : 0 ≤ R) (hd : ∀ α, 0 ≤ d α) (hM : 0 ≤ M (j+1))
    (hprev : total d j ≤ constant a M j * R)
    (htop : ∀ α, degree α = j+1 →
      a * d α ≤ R + (2 ^ (j+1) - 1) * M (j+1) * total d j) :
    total d (j+1) ≤ constant a M (j+1) * R := by
  let B := (2 ^ (j+1) - 1) * M (j+1)
  have hB : 0 ≤ B := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) hM
  have hT : 0 ≤ total d j := sum_nonneg fun _ _ => hd _
  have he : 0 ≤ (R + B * total d j) / a := by positivity
  have hc : ((layer (j+1)).card : ℝ) ≤ 3 * ((j+2).choose 2 : ℝ) := by
    exact_mod_cast next_card j
  have hh : (∑ α ∈ layer (j+1), d α) ≤
      (3 * ((j+2).choose 2 : ℝ) / a) * (R + B * total d j) := by
    calc
      _ ≤ ∑ _α ∈ layer (j+1), (R + B * total d j) / a :=
        sum_le_sum fun α hα => (le_div_iff₀' ha).mpr (htop α (mem_layer.mp hα))
      _ = ((layer (j+1)).card : ℝ) * ((R + B * total d j) / a) := by
        rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hc he).trans_eq (by ring)
  rw [total_succ,constant]
  refine (add_le_add le_rfl hh).trans ?_
  have h₁ := add_le_add hprev (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl R) (mul_le_mul_of_nonneg_left hprev hB))
    (show 0 ≤ 3 * ((j+2).choose 2 : ℝ) / a by positivity))
  exact h₁.trans_eq (by unfold B; ring)

end Curvature.Elliptic.GradientEstimates
