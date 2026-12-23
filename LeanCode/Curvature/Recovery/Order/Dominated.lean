import Curvature.Optical.FixedFace.Ordinary.Families

/-!
# Uniform bounds for finite sums and products

For the statements after `st:fd175-1:spatial-data` in which a constant depends only on fixed
parameters. The index of the relation `f ≲ g` runs over all the data with these parameters, and one
finite constant bounds `f` by `g` for all of them. The relation is compatible with finite sums,
products and powers, so the constants inside an argument need not be named.
-/

open Set
open scoped ENNReal NNReal
noncomputable section

namespace Curvature.Optical.FixedFace.Dominated

variable {ι κ : Type*} {f f₁ f₂ g g₁ g₂ w : ι → ℝ≥0∞}

theorem refl (f : ι → ℝ≥0∞) : f ≲ f := of_le fun _ => le_rfl

theorem le_right (h : f ≲ g) (hg : ∀ i, g i ≤ w i) : f ≲ w := h.trans (of_le hg)

theorem zero (g : ι → ℝ≥0∞) : (fun _ => 0) ≲ g := of_le fun _ => zero_le

theorem add_add (h₁ : f₁ ≲ g₁) (h₂ : f₂ ≲ g₂) :
    (fun i => f₁ i + f₂ i) ≲ fun i => g₁ i + g₂ i :=
  (h₁.le_right fun _ => le_self_add).add (h₂.le_right fun _ => le_add_self)

/-- A natural number as a factor on the left. -/
theorem natCast_mul (h : f ≲ g) (n : ℕ) : (fun i => (n : ℝ≥0∞) * f i) ≲ g :=
  le_of (fun i => by rw [ENNReal.ofReal_natCast]) (h.scale n)

theorem sum (s : Finset κ) {F : κ → ι → ℝ≥0∞} (h : ∀ a ∈ s, F a ≲ g) :
    (fun i => ∑ a ∈ s, F a i) ≲ g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero g
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem prod (s : Finset κ) {F G : κ → ι → ℝ≥0∞} (h : ∀ a ∈ s, F a ≲ G a) :
    (fun i => ∏ a ∈ s, F a i) ≲ fun i => ∏ a ∈ s, G a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using refl _
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem rpow (h : f ≲ g) {a : ℝ} (ha : 0 ≤ a) : (fun i => f i ^ a) ≲ fun i => g i ^ a := by
  obtain ⟨K,hK⟩ := h
  refine ⟨K ^ a,fun i => (ENNReal.rpow_le_rpow (hK i) ha).trans_eq ?_⟩
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha,ENNReal.coe_rpow_of_nonneg _ ha]

theorem lt_top (h : f ≲ g) {i : ι} (hg : g i < ⊤) : f i < ⊤ := by
  obtain ⟨K,hK⟩ := h
  exact (hK i).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg)

/-- The bound with a real constant that is at least one. -/
theorem bound (h : f ≲ g) : ∃ c : ℝ, 1 ≤ c ∧ ∀ i, f i ≤ ENNReal.ofReal c * g i := by
  obtain ⟨K,hK⟩ := h
  refine ⟨max 1 K,le_max_left _ _,fun i => (hK i).trans (mul_le_mul_left ?_ _)⟩
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- A map of the data preserves uniform bounds. -/
theorem comp (h : f ≲ g) {ι' : Type*} (u : ι' → ι) : (fun i => f (u i)) ≲ fun i => g (u i) := by
  obtain ⟨K,hK⟩ := h
  exact ⟨K,fun i => hK (u i)⟩

end Curvature.Optical.FixedFace.Dominated
