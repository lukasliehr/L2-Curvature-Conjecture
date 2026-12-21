import Curvature.Einstein.State.MixedBounds.Differentiate

/-!
# Square-integrable bounds on the mixed derivatives

For `st:a15-wave:iteration`, each monomial in the differentiated
nonlinear equation has at least one state factor, possibly just one.
Use the finite tame product directly on this state. Its order-two
norm supplies all factors except the high one.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration.MixedBounds

open Reduction (E State)
open Commutator (Slice Bound Envelope monomial)
open Weighted (MemSobolev degree unweightedNorm)
open Sobolev (MultiIndex axis)

variable {L : Region} {r m : ℕ} {H : ℝ}

private theorem estimate_envelope {e : Slice L → Domain → ℝ}
    (he : Envelope L r 0 1 m e) (hr : 2 ≤ r) (hH : 1 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : Slice L, MemSobolev ⊤ r Z.V → size 2 Z.V ≤ H →
      eLpNorm (e Z) 2 volume ≤ ENNReal.ofReal (C * size r Z.V) := by
  induction he with
  | zero => exact ⟨0,le_rfl,fun _ _ _ => by simp⟩
  | @term ι inst β σ C hC hd hy hn hm =>
    have hne : (Finset.univ : Finset ι).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ]; exact hn)
    have hσ (i : ι) : σ i = 0 := by
      have hh := (Finset.single_le_sum (f := fun i => if σ i = 1 then (1:ℕ) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hy
      split at hh <;> omega
    let B := (tameConstant r (Fintype.card ι)).toReal * H^(Fintype.card ι-1)
    have hH' : 0 ≤ H := zero_le_one.trans hH
    have hB : 0 ≤ B := by unfold B; positivity
    refine ⟨C*B,mul_nonneg hC hB,fun Z hf hl => ?_⟩
    have hs : unweightedNorm ⊤ 2 Z.V ≤ ENNReal.ofReal H :=
      (ENNReal.ofReal_toReal (hf.lower_order hr).2.ne).symm.trans_le (ENNReal.ofReal_le_ofReal hl)
    have ht := tame_product (E := fun _ => State) hne hr hd Z.smoothV hf
      (fun _ => ContinuousLinearMap.id ℝ State)
      (fun _ _ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => (one_mul _).symm.le)
    have hx : monomial β σ Z =
        jetProduct Finset.univ β (fun _ => ContinuousLinearMap.id ℝ State ∘ Z.V) := by
      funext x
      simp only [monomial,jetProduct,hσ]
      rfl
    change eLpNorm (C • monomial β σ Z) 2 volume ≤ _
    rw [hx,eLpNorm_const_smul,← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg hC,
      mul_assoc,ENNReal.ofReal_mul hC]
    apply mul_le_mul_right
    rw [Finset.card_univ] at ht
    unfold B size
    rw [ENNReal.ofReal_mul hB, ENNReal.ofReal_toReal hf.2.ne,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (tameConstant_finite _ _).ne,ENNReal.ofReal_pow hH']
    exact ht.trans (mul_le_mul_left (mul_le_mul_right (pow_le_pow_left₀ (zero_le) hs _) _) _)
  | add he hf h₁ h₂ =>
    obtain ⟨C,hC,hc⟩ := h₁
    obtain ⟨B,hB,hb⟩ := h₂
    refine ⟨C+B,add_nonneg hC hB,fun Z hZ hl => ?_⟩
    have hu : 0 ≤ size r Z.V := ENNReal.toReal_nonneg
    rw [Pi.add_apply,add_mul,ENNReal.ofReal_add (mul_nonneg hC hu) (mul_nonneg hB hu)]
    exact (eLpNorm_add_le (he.continuous Z).aestronglyMeasurable
      (hf.continuous Z).aestronglyMeasurable (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
        (add_le_add (hc Z hZ hl) (hb Z hZ hl))

theorem component (L : Region) (hH : 1 ≤ H) (hr : 2 ≤ r)
    (j : ℕ) (α : MultiIndex 3) (hd : degree α + j ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {K : Region} {T : ℝ} {G : Field E} {U : Field State},
        ∀ _h : SmoothPath K L T G U, Solves T G U U → ∀ t ∈ Icc (-T) T, size 2 (U t) ≤ H →
          eLpNorm (fun x => iteratedDerivWithin j (fun s => jets α U s x) (Icc (-T) T) t)
            2 volume ≤ ENNReal.ofReal (C * size r (U t)) := by
  obtain ⟨v,hv,he⟩ := mixed_expression L j α
  obtain ⟨e,he',hh⟩ := hv.mono hd le_rfl le_rfl le_rfl
  obtain ⟨C,hC,hc⟩ := estimate_envelope he' hr hH
  refine ⟨C,hC,?_⟩
  intro K T G U h hs t ht hl
  have hm := h.smooth.memSobolev r ht
  have hp := hc (sample h t) ((sample_V h ht).symm ▸ hm) ((sample_V h ht).symm ▸ hl)
  rw [sample_V h ht] at hp
  refine le_trans (eLpNorm_mono fun x => ?_) hp
  rw [he h hs t ht x]
  exact (hh _ _).trans_eq (Real.norm_of_nonneg (he'.nonneg _ _)).symm

end Curvature.Einstein.Iteration.MixedBounds
