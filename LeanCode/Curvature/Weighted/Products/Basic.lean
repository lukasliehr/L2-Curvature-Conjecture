import Curvature.Weighted.WeakCalculus
import Curvature.Weighted.Identification

/-!
# Weighted derivative bounds

`sc:weighted:products` (3) and the multi-index estimates for (2), (4)
and (6). The estimates use the Cartesian norm without multiplicities
and are valid on any open set.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

namespace Curvature.Weighted
open Sobolev Mixed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Region} {s m : ℕ}
    {f : X → E} {g : X → F} {α : Index} {δ γ : ℝ} {M : ℝ≥0∞}

theorem vol_top : vol ⊤ = volume := by rw [vol, Opens.coe_top, Measure.restrict_univ]

theorem le_of_sq_eNorm {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  rw [← ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num),
    ENNReal.rpow_two, ENNReal.rpow_two]
  exact h

theorem partial_le_weightedNorm (f : X → E) (δ : ℝ) (Ω : Region) (ha : degree α ≤ s) :
    eLpNorm (weightedPartial Ω δ α f) 2 (vol Ω) ≤ weightedNorm Ω s δ f := by
  apply le_of_sq_eNorm
  rw [weightedNorm_sq, normSq]
  have h := Finset.single_le_sum (f := fun a : JetIndex s =>
    eLpNorm (weightedPartial Ω δ a.val f) 2 (vol Ω) ^ 2) (fun _ _ => zero_le)
    (Finset.mem_univ (⟨α, mem_indices.mpr ha⟩ : JetIndex s))
  exact h

theorem MemWeighted.partial_le (_hf : MemWeighted Ω s δ f) (ha : degree α ≤ s) :
    eLpNorm (weightedPartial Ω δ α f) 2 (vol Ω) ≤ weightedNorm Ω s δ f :=
  partial_le_weightedNorm f δ Ω ha

theorem weightedNorm_le_of_embedding (e : JetIndex m ↪ JetIndex s)
    (h : ∀ a : JetIndex m, eLpNorm (weightedPartial Ω γ a.val g) 2 (vol Ω) ≤
      eLpNorm (weightedPartial Ω δ (e a).val f) 2 (vol Ω)) :
    weightedNorm Ω m γ g ≤ weightedNorm Ω s δ f := by
  apply le_of_sq_eNorm
  rw [weightedNorm_sq, weightedNorm_sq]
  unfold normSq
  refine le_trans ?_ (Finset.sum_le_sum_of_subset
    (Finset.subset_univ (Finset.univ.map e)))
  rw [Finset.sum_map]
  exact Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (zero_le) (h a) _

theorem weightedNorm_mono_order (hm : m ≤ s) (f : X → E) (Ω : Region) (δ : ℝ) :
    weightedNorm Ω m δ f ≤ weightedNorm Ω s δ f := by
  let e : JetIndex m ↪ JetIndex s :=
    ⟨fun a => ⟨a.val, mem_indices.mpr ((mem_indices.mp a.property).trans hm)⟩,
      fun _ _ he => Subtype.ext (congrArg (fun x : JetIndex s => x.val) he)⟩
  exact weightedNorm_le_of_embedding e fun _ => le_rfl

theorem MemWeighted.of_le (hf : MemWeighted Ω s δ f) (hm : m ≤ s) :
    MemWeighted Ω m δ f :=
  ⟨hf.1.of_le hm, lt_of_le_of_lt (weightedNorm_mono_order hm f Ω δ) hf.2⟩

/-- Increasing the weight index weakens every individual multiplier. -/
theorem weightedNorm_mono_weight (h : δ ≤ γ) (f : X → E) (Ω : Region) (s : ℕ) :
    weightedNorm Ω s γ f ≤ weightedNorm Ω s δ f := by
  apply weightedNorm_le_of_embedding (Function.Embedding.refl _)
  intro a
  apply eLpNorm_mono
  intro x
  simp only [weightedPartial, norm_smul, Real.norm_of_nonneg (factor_pos _ _ _).le]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (weight_ge_one x)
      (show exponent γ a.val ≤ exponent δ a.val by unfold exponent; linarith)) (norm_nonneg _)

theorem MemWeighted.mono_weight (hf : MemWeighted Ω s δ f) (h : δ ≤ γ) :
    MemWeighted Ω s γ f :=
  ⟨hf.1, lt_of_le_of_lt (weightedNorm_mono_weight h f Ω s) hf.2⟩

/-- Cost of combining uniform component bounds by the finite square sum. -/
def jetCount (s : ℕ) : ℝ≥0∞ := (Fintype.card (JetIndex s) : ℝ≥0∞) ^ (1 / 2 : ℝ)

theorem jetCount_lt_top (s : ℕ) : jetCount s < ⊤ :=
  ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.natCast_ne_top _)

theorem square_sum_bound {I : Type*} [Fintype I] (v : I → ℝ≥0∞)
    (h : ∀ a, v a ≤ M) :
    (∑ a, v a ^ 2) ^ (1 / 2 : ℝ) ≤ (Fintype.card I : ℝ≥0∞) ^ (1 / 2 : ℝ) * M := by
  have he := Finset.sum_le_card_nsmul Finset.univ (fun a => v a ^ 2) (M ^ 2)
    (fun a _ => pow_le_pow_left₀ (zero_le) (h a) 2)
  rw [Finset.card_univ, nsmul_eq_mul] at he
  refine (ENNReal.rpow_le_rpow he (show (0 : ℝ) ≤ 1 / 2 by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_two, one_div,
    ENNReal.rpow_rpow_inv two_ne_zero]

theorem weightedNorm_le_of_partials
    (h : ∀ a : JetIndex s, eLpNorm (weightedPartial Ω δ a.val f) 2 (vol Ω) ≤ M) :
    weightedNorm Ω s δ f ≤ jetCount s * M :=
  square_sum_bound _ h

theorem unweightedNorm_le_of_partials
    (h : ∀ a : JetIndex s, eLpNorm (derivative Ω a.val f) 2 (vol Ω) ≤ M) :
    unweightedNorm Ω s f ≤ jetCount s * M :=
  square_sum_bound _ h

@[simp] theorem degree_unit (i : Fin 3) : degree (unitIndex i) = 1 := by
  simpa only [zero_add, degree_zero] using degree_step 0 i

theorem coordinateDirections_unit (i : Fin 3) :
    coordinateDirections (unitIndex i) = [axis i] := by
  simpa only [zero_add, coordinateDirections_zero, List.nil_append, List.perm_singleton] using
    coordinateDirections_step 0 i

theorem factor_step (δ : ℝ) (α : Index) (i : Fin 3) :
    factor (δ - 1) α = factor δ (α + unitIndex i) := by
  funext x
  unfold factor exponent
  rw [degree_step, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

theorem LocalSobolev.first_weak (hf : LocalSobolev Ω (s + 1) f) (i : Fin 3) :
    HasWeakDeriv volume Ω [axis i] f (derivative Ω (unitIndex i) f) := by
  simpa only [HasWeakPartial, coordinateDirections_unit] using
    hf.partial (α := unitIndex i) (by simp)

theorem LocalSobolev.first_partial (hf : LocalSobolev Ω (s + 1) f) (i : Fin 3)
    (ha : degree α ≤ s) :
    HasWeakPartial Ω α (derivative Ω (unitIndex i) f) (derivative Ω (α + unitIndex i) f) := by
  have h := hf.partial (α := α + unitIndex i) (by rw [degree_step]; omega)
  exact (hf.first_weak i).of_append (HasWeakDeriv.perm h
    ((coordinateDirections_step α i).trans List.perm_append_comm))

variable [CompleteSpace E]

theorem LocalSobolev.first_derivative (hf : LocalSobolev Ω (s + 1) f) (i : Fin 3) :
    LocalSobolev Ω s (derivative Ω (unitIndex i) f) := by
  refine ⟨hf.partial_local (by simp), fun a => ?_⟩
  have ha := mem_indices.mp a.property
  exact ⟨_, hf.partial_local (α := a.val + unitIndex i) (by rw [degree_step]; omega),
    hf.first_partial i ha⟩

theorem LocalSobolev.first_bound (hf : LocalSobolev Ω (s + 1) f) (i : Fin 3) (δ : ℝ) :
    weightedNorm Ω s (δ - 1) (derivative Ω (unitIndex i) f) ≤ weightedNorm Ω (s + 1) δ f := by
  let e : JetIndex s ↪ JetIndex (s + 1) :=
    ⟨fun a => ⟨a.val + unitIndex i, mem_indices.mpr (by rw [degree_step]
                                                        exact Nat.add_le_add_right
                                                          (mem_indices.mp a.property) _)⟩,
      fun _ _ he => Subtype.ext (add_right_cancel (congrArg Subtype.val he))⟩
  apply weightedNorm_le_of_embedding e
  intro a
  apply le_of_eq
  apply eLpNorm_congr_ae
  filter_upwards [derivative_unique (hf.first_partial i (mem_indices.mp a.property))] with x hx
  rw [weightedPartial, weightedPartial, hx, factor_step]
  rfl

theorem MemWeighted.first_derivative (hf : MemWeighted Ω (s + 1) δ f) (i : Fin 3) :
    MemWeighted Ω s (δ - 1) (derivative Ω (unitIndex i) f) :=
  ⟨hf.1.first_derivative i, lt_of_le_of_lt (hf.1.first_bound i δ) hf.2⟩

end Curvature.Weighted
