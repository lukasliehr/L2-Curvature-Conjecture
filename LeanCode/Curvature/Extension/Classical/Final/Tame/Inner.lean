import Curvature.Extension.Classical.Boundary.Weak
import Curvature.Analysis.MixedProduct.Indices

/-!
# Retaining low derivatives on the inner ball

Part 8, Theorem 42.12, item (3). Split each derivative word after at
most m letters. Its remaining letters occur in the low weighted norm
of the translated class. This costs a factor of at most 4^m on B₃.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

namespace Curvature.Extension.Classical.Final

open Weighted Sobolev

variable {m s : ℕ} {ν : ℝ} {β : Weighted.Index}

private theorem split_partial (h : degree β ≤ m+s) :
    ∃ γ : JetIndex m, ∃ α : JetIndex s,
      (coordinateDirections γ.val ++ coordinateDirections α.val).Perm (coordinateDirections β) := by
  let l := Mixed.word β
  have he : l.map axis = coordinateDirections β := by
    simp only [l, Mixed.word, List.map_flatMap, List.map_replicate, coordinateDirections, axis]
  have hl : l.length ≤ m+s := by
    rw [← List.length_map (f := axis), he, coordinateDirections_length]
    exact h
  have hc (w : List (Fin 3)) : degree (Sobolev.multiplicity w) = w.length := by
    rw [degree, ← coordinateDirections_length, ← (coordinateDirections_perm w).length_eq,
      List.length_map]
  let γ : JetIndex m := ⟨Sobolev.multiplicity (l.take m), Weighted.mem_indices.mpr
    (by rw [hc, List.length_take]; exact min_le_left _ _)⟩
  let α : JetIndex s := ⟨Sobolev.multiplicity (l.drop m), Weighted.mem_indices.mpr
    (by rw [hc, List.length_drop]; omega)⟩
  refine ⟨γ, α, ?_⟩
  have hp := ((coordinateDirections_perm (l.take m)).append
    (coordinateDirections_perm (l.drop m))).symm
  rw [← List.map_append, List.take_append_drop, he] at hp
  exact hp

private theorem inner_multiplier (ν : ℝ) (γ : JetIndex m) (α : JetIndex s)
    (h : (coordinateDirections γ.val ++ coordinateDirections α.val).Perm (coordinateDirections β))
    {x : X} (hx : ‖x‖ < 3) :
    multiplier ν β x ≤ (4:ℝ)^m * multiplier ν α.val x := by
  have hd : degree β = degree γ.val + degree α.val := by
    simpa only [degree, List.length_append, coordinateDirections_length] using h.length_eq.symm
  have hp : 1 ≤ p x := le_add_of_nonneg_right (norm_nonneg _)
  have hp' : p x ≤ 4 := by unfold p; linarith
  have he : exponent ν β = degree γ.val + exponent ν α.val := by
    rw [exponent, exponent, hd, Nat.cast_add]
    ring
  rw [multiplier, multiplier, he, Real.rpow_add (p_pos x), Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (p_pos x).le hp' _).trans
      (pow_le_pow_right₀ (by norm_num) (Weighted.mem_indices.mp γ.property)))
    (Real.rpow_nonneg (p_pos x).le _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ι : Type} [Fintype ι] {L : Layout s ι}

theorem term_le_space (u : Space L E ν) (α : JetIndex s) :
    termNorm ⊤ ν α.val u.repr ≤ ENNReal.ofReal ‖u‖ := by
  obtain ⟨i, rfl⟩ := L.covers α
  rw [termNorm, ← eLpNorm_congr_ae (u.entry_ae i), ← Lp.enorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le u.val i)

theorem inner_term_bound {f : X → E} (hf : ContDiff ℝ ∞ f)
    (u : JetIndex m → Space L E ν) {B : ℝ}
    (hu : ∀ γ, classicalPartial γ.val f =ᵐ[volume] (u γ).repr)
    (hb : ∀ γ, ‖u γ‖ ≤ B) (h : degree β ≤ m+s) :
    eLpNorm (term ⊤ ν β f) 2 (vol (Weighted.ball 3)) ≤ ENNReal.ofReal (4^m * B) := by
  obtain ⟨γ, α, hp⟩ := split_partial h
  have hγ : HasWeakPartial ⊤ γ.val f (u γ).repr :=
    HasWeakDeriv.congr (hasWeakPartial_of_contDiffOn hf.contDiffOn γ.val)
      EventuallyEq.rfl (ae_restrict_of_ae (hu γ))
  have hα := (u γ).mem.1.weak α
  have he : derivative ⊤ β f =ᵐ[vol ⊤] derivative ⊤ α.val (u γ).repr :=
    derivative_unique ((HasWeakDeriv.append hγ hα).perm hp)
  have hr : vol (Weighted.ball 3) ≤ vol ⊤ :=
    Measure.restrict_mono_set _ (subset_univ _)
  have hle : eLpNorm (term ⊤ ν β f) 2 (vol (Weighted.ball 3)) ≤
      ENNReal.ofReal ((4:ℝ)^m) * eLpNorm (term ⊤ ν α.val (u γ).repr) 2 (vol (Weighted.ball 3)) := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 2
    filter_upwards [he.filter_mono (ae_mono hr),
      ae_restrict_mem (Weighted.ball 3).isOpen.measurableSet] with x hx hball
    simp only [term, hx, norm_smul, Real.norm_of_nonneg (multiplier_pos _ _ _).le]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (inner_multiplier ν γ α hp hball) (norm_nonneg _)
  rw [ENNReal.ofReal_mul (by positivity)]
  exact hle.trans (mul_le_mul_right ((eLpNorm_mono_measure _ hr).trans
    ((term_le_space _ _).trans (ENNReal.ofReal_le_ofReal (hb γ)))) _)

end Curvature.Extension.Classical.Final
