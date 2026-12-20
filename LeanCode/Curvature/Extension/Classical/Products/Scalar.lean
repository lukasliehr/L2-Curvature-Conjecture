import Curvature.Extension.Classical.Representatives
import Curvature.Weighted.Products

/-!
# Scalar multiplication on the spaces of the coupled system

Lemma 42.5, `st:classical-extension:map`. Transfer the product estimates
of Section 5 through the bounded changes of weights. The operator norm
of each resulting bilinear map is independent of the two arguments.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {r s t : ℕ} {α β γ : ℝ} {ι : Type} [Fintype ι] {L : Layout s ι}

theorem Space.original_bound (u : Space L E α) :
    (weightedNorm ⊤ s α u.repr).toReal ≤ backConstant s α * ‖u‖ := by
  obtain ⟨v, rfl⟩ := (changeLayout L E α).surjective u
  rw [repr, LinearEquiv.symm_apply_apply, ← Hs.norm_eq]
  have h := (jetMap_antilipschitz L E α).le_mul_dist v 0
  rw [map_zero, dist_zero_right, dist_zero_right] at h
  exact h

theorem Mem.space_bound (L : Layout s ι) {f : X → E} (hf : Mem ⊤ s α f) :
    ‖hf.toSpace L‖ ≤ ‖jetMap L E α‖ * (weightedNorm ⊤ s α f).toReal := by
  rw [← (mem_iff.mp hf).norm_toHs ℝ]
  exact (jetMap L E α).le_opNorm _

structure ScalarProduct (r s t : ℕ) (α β γ : ℝ) where
  bound : ℝ≥0∞
  finite : bound < ⊤
  estimate : ∀ {f g : X → ℝ}, MemWeighted ⊤ r α f → MemWeighted ⊤ s β g →
    MemWeighted ⊤ t γ (f * g) ∧
    weightedNorm ⊤ t γ (f * g) ≤ bound * weightedNorm ⊤ r α f * weightedNorm ⊤ s β g

namespace ScalarProduct

variable (h : ScalarProduct r s t α β γ)

def value (u : Ordered ℝ r α) (v : Ordered ℝ s β) : Ordered ℝ t γ :=
  (mem_iff.mpr (h.estimate (mem_iff.mp u.mem) (mem_iff.mp v.mem)).1).toSpace (orderedLayout t)

theorem value_repr (u : Ordered ℝ r α) (v : Ordered ℝ s β) :
    (h.value u v).repr =ᵐ[vol ⊤] u.repr * v.repr :=
  (mem_iff.mpr (h.estimate (mem_iff.mp u.mem) (mem_iff.mp v.mem)).1).repr_toSpace _

theorem value_bound (u : Ordered ℝ r α) (v : Ordered ℝ s β) :
    ‖h.value u v‖ ≤ (‖jetMap (orderedLayout t) ℝ γ‖ * h.bound.toReal *
      backConstant r α * backConstant s β) * ‖u‖ * ‖v‖ := by
  have hu := mem_iff.mp u.mem
  have hv := mem_iff.mp v.mem
  obtain ⟨hm, hb⟩ := h.estimate hu hv
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top h.finite.ne hu.2.ne) hv.2.ne) hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at ht
  have h₁ := u.original_bound
  have h₂ := v.original_bound
  refine ((mem_iff.mpr hm).space_bound (orderedLayout t)).trans ?_
  calc
    _ ≤ ‖jetMap (orderedLayout t) ℝ γ‖ *
        (h.bound.toReal * ((backConstant r α : ℝ) * ‖u‖) *
          ((backConstant s β : ℝ) * ‖v‖)) := by
      exact mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left h₁ ENNReal.toReal_nonneg) h₂ ENNReal.toReal_nonneg
          (by positivity))) (norm_nonneg (jetMap (orderedLayout t) ℝ γ))
    _ = _ := by ring

theorem bilinear : IsBoundedBilinearMap ℝ
    (fun z : Ordered ℝ r α × Ordered ℝ s β => h.value z.1 z.2) := by
  constructor
  · intro u v w
    apply Space.ext
    filter_upwards [h.value_repr (u + v) w, h.value_repr u w, h.value_repr v w,
      Space.repr_add u v, Space.repr_add (h.value u w) (h.value v w)] with x he hf hg hu hv
    simp only [he, hv, Pi.add_apply, Pi.mul_apply, hu, hf, hg, add_mul]
  · intro c u w
    apply Space.ext
    filter_upwards [h.value_repr (c • u) w, h.value_repr u w,
      Space.repr_smul c u, Space.repr_smul c (h.value u w)] with x he hf hu hv
    simp only [he, hv, Pi.smul_apply, Pi.mul_apply, hu, hf, smul_eq_mul, mul_assoc]
  · intro u v w
    apply Space.ext
    filter_upwards [h.value_repr u (v + w), h.value_repr u v, h.value_repr u w,
      Space.repr_add v w, Space.repr_add (h.value u v) (h.value u w)] with x he hf hg hu hv
    simp only [he, hv, Pi.add_apply, Pi.mul_apply, hu, hf, hg, mul_add]
  · intro c u w
    apply Space.ext
    filter_upwards [h.value_repr u (c • w), h.value_repr u w,
      Space.repr_smul c w, Space.repr_smul c (h.value u w)] with x he hf hu hv
    simp only [he, hv, Pi.smul_apply, Pi.mul_apply, hu, hf, smul_eq_mul]
    ring
  · refine ⟨1 + (‖jetMap (orderedLayout t) ℝ γ‖ * h.bound.toReal *
      backConstant r α * backConstant s β), by positivity, ?_⟩
    exact fun u v => (h.value_bound u v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)) (norm_nonneg _))

def op : Ordered ℝ r α →L[ℝ] Ordered ℝ s β →L[ℝ] Ordered ℝ t γ :=
  h.bilinear.toContinuousLinearMap

theorem op_repr (u : Ordered ℝ r α) (v : Ordered ℝ s β) :
    (h.op u v).repr =ᵐ[vol ⊤] u.repr * v.repr :=
  h.value_repr u v

def relax (h : ScalarProduct r s t α β γ) {γ' : ℝ} (he : γ ≤ γ') :
    ScalarProduct r s t α β γ' where
  bound := h.bound
  finite := h.finite
  estimate hf hg := by
    obtain ⟨ha, hb⟩ := h.estimate hf hg
    exact ⟨ha.mono_weight he, (weightedNorm_mono_weight he _ _ _).trans hb⟩

end ScalarProduct

def scalarAA : ScalarProduct 2 2 2 (-1/2) (-1/2) (-1/2) :=
  ScalarProduct.relax (γ := -1/2 + -1/2)
    ⟨productConstant _ _, productConstant_lt_top _ _, fun hf hg => hf.two_mul_two hg⟩
    (by norm_num)

def scalarAT : ScalarProduct 2 1 1 (-1/2) (-3/2) (-3/2) :=
  ScalarProduct.relax (γ := -1/2 + -3/2)
    ⟨productConstant _ _, productConstant_lt_top _ _, fun hf hg =>
      ⟨(hf.two_mul_one hg).1, (hf.two_mul_one hg).2.2⟩⟩ (by norm_num)

def scalarTT : ScalarProduct 1 1 0 (-3/2) (-3/2) (-5/2) :=
  ScalarProduct.relax (γ := -3/2 + -3/2)
    ⟨productConstant _ _, productConstant_lt_top _ _, fun hf hg => hf.one_mul_one hg⟩
    (by norm_num)

def scalarAZ : ScalarProduct 2 0 0 (-1/2) (-5/2) (-5/2) :=
  ScalarProduct.relax (γ := -1/2 + -5/2)
    ⟨pointConstant _, pointConstant_lt_top _, fun hf hg => hf.mul_two_zero hg⟩ (by norm_num)

end Curvature.Extension.Classical
