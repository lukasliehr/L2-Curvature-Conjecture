import Curvature.Einstein.State.Commutator.Expansion
import Curvature.Einstein.State.Pair

/-!
# L² estimates of the commuted products

Apply the two-field tame product bound separately to each monomial.
Its order-two case only uses the H² norm of V as a coefficient.
The constants are independent of the slice, clock interval, and
any supports of the fields.

See `st:fd029-1:normalized-energy`.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration.Commutator
open Sobolev (MultiIndex indices)
open Weighted (MemSobolev degree)
open Reduction (State)

variable {L : Region} {H : ℝ} {r : ℕ}

structure Control (r : ℕ) (H : ℝ) (Z : Slice L) : Prop where
  memV : MemSobolev ⊤ r Z.V
  memY : MemSobolev ⊤ r Z.Y
  lowV : size 2 Z.V ≤ H
  lowY : 3 ≤ r → size 2 Z.Y ≤ H

def high (r : ℕ) (Z : Slice L) := size r Z.V + size r Z.Y

theorem high_nonneg (r : ℕ) (Z : Slice L) : 0 ≤ high r Z :=
  add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem field_eq (Z : Slice L) (i : Fin 2) :
    Z.field i = fun x => pair Z.V Z.Y x i := by
  fin_cases i <;> rfl

theorem Envelope.estimate {e : Slice L → Domain → ℝ} {m : ℕ}
    (he : Envelope L r 1 2 m e) (hr : 2 ≤ r) (hH : 1 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z, Control r H Z → eLpNorm (e Z) 2 volume ≤ ENNReal.ofReal (C * high r Z) := by
  induction he with
  | zero => exact ⟨0,le_rfl,fun _ _ => by simp⟩
  | @term ι inst β σ C hC hd hy hn hm =>
    have hne : (Finset.univ : Finset ι).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
    have hcount : (Finset.univ.filter fun i => σ i = 1).card ≤ 1 := by
      rw [Finset.card_filter]
      exact hy
    let B := (tameConstant r (Fintype.card ι)).toReal * (2*H)^(Fintype.card ι-1)
    have hH' : 0 ≤ H := zero_le_one.trans hH
    have hB : 0 ≤ B := by unfold B; positivity
    refine ⟨C*B,mul_nonneg hC hB,fun Z hZ => ?_⟩
    have h := tame_pair Finset.univ β σ hr H hH hne hd hcount Z.smoothV Z.smoothY
      hZ.memV hZ.memY hZ.lowV hZ.lowY
    rw [Finset.card_univ] at h
    have hx : monomial β σ Z = jetProduct Finset.univ β (fun i x => pair Z.V Z.Y x (σ i)) := by
      funext x
      simp only [monomial,jetProduct,field_eq]
    change eLpNorm (C • monomial β σ Z) 2 volume ≤ _
    rw [hx,eLpNorm_const_smul,← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg hC,
      mul_assoc,ENNReal.ofReal_mul hC]
    exact mul_le_mul_right h _
  | add he hf h₁ h₂ =>
    obtain ⟨C,hC,hc⟩ := h₁
    obtain ⟨B,hB,hb⟩ := h₂
    refine ⟨C+B,add_nonneg hC hB,fun Z hZ => ?_⟩
    rw [Pi.add_apply,add_mul,ENNReal.ofReal_add (mul_nonneg hC (high_nonneg _ _))
      (mul_nonneg hB (high_nonneg _ _))]
    exact (eLpNorm_add_le (he.continuous Z).aestronglyMeasurable
      (hf.continuous Z).aestronglyMeasurable (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
        (add_le_add (hc Z hZ) (hb Z hZ))

theorem Bound.estimate {V : Type*} [NormedAddCommGroup V] {u : Slice L → Domain → V}
    {m : ℕ} (h : Bound r 1 2 m u) (hr : 2 ≤ r) (hH : 1 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z, Control r H Z →
      eLpNorm (u Z) 2 volume ≤ ENNReal.ofReal (C * high r Z) := by
  obtain ⟨e,he,hb⟩ := h
  obtain ⟨C,hC,hc⟩ := he.estimate hr hH
  refine ⟨C,hC,fun Z hZ => le_trans ?_ (hc Z hZ)⟩
  exact eLpNorm_mono fun x => (hb Z x).trans_eq (Real.norm_of_nonneg (he.nonneg Z x)).symm

theorem constants (L : Region) (hr : 2 ≤ r) (hH : 1 ≤ H) :
    ∃ C : MultiIndex 3 → ℝ, (∀ α, 0 ≤ C α) ∧ ∀ α ∈ indices 3 r, ∀ Z : Slice L,
      Control r H Z → eLpNorm (forcing α Z) 2 volume ≤ ENNReal.ofReal (C α * high r Z) := by
  have ha (α : MultiIndex 3) : ∃ C : ℝ, 0 ≤ C ∧ (α ∈ indices 3 r → ∀ Z : Slice L,
      Control r H Z → eLpNorm (forcing α Z) 2 volume ≤ ENNReal.ofReal (C * high r Z)) := by
    by_cases hm : α ∈ indices 3 r
    · have h₀ := (Bound.forcing_bound L α).mono (Sobolev.mem_indices.mp hm) le_rfl le_rfl le_rfl
      obtain ⟨C,hC,hc⟩ := h₀.estimate hr hH
      exact ⟨C,hC,fun _ => hc⟩
    · exact ⟨0,le_rfl,fun h => (hm h).elim⟩
  choose C hC hc using ha
  exact ⟨C,hC,hc⟩

theorem square_sum (L : Region) (hr : 2 ≤ r) (hH : 1 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : Slice L, Control r H Z →
      Real.sqrt (∑ α ∈ indices 3 r, (eLpNorm (forcing α Z) 2 volume).toReal ^ 2) ≤
        C * high r Z := by
  obtain ⟨C,hC,hc⟩ := constants L hr hH
  refine ⟨Real.sqrt (∑ α ∈ indices 3 r, C α ^ 2),Real.sqrt_nonneg _,fun Z hZ => ?_⟩
  have hb (α) (ha : α ∈ indices 3 r) := ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (hC α) (high_nonneg r Z)) (hc α ha Z hZ)
  calc
    _ ≤ Real.sqrt (∑ α ∈ indices 3 r, (C α * high r Z) ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun α ha =>
        pow_le_pow_left₀ ENNReal.toReal_nonneg (hb α ha) _)
    _ = _ := by
      simp only [mul_pow,← Finset.sum_mul]
      rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sqrt_sq (high_nonneg r Z)]

theorem forcing_memLp {Z : Slice L} (hZ : Control r H Z) (hr : 2 ≤ r) (hH : 1 ≤ H)
    {α : MultiIndex 3} (ha : α ∈ indices 3 r) : MemLp (forcing α Z) 2 volume := by
  obtain ⟨_,_,hc⟩ := constants L hr hH
  exact ⟨(smooth_forcing Z α).continuous.aestronglyMeasurable,
    (hc α ha Z hZ).trans_lt ENNReal.ofReal_lt_top⟩

end Curvature.Einstein.Iteration.Commutator
