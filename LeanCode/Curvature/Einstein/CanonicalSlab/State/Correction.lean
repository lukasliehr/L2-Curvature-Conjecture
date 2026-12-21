import Curvature.Einstein.CanonicalSlab.State.Raw

/-!
# The polynomial cost of imposing the initial gauge

Use the compact set of canonical metrics determined only by Λ. A derivative
of the smooth coefficient inserts at most one new state factor. In every
term one factor is estimated at the prescribed order and at most r others
at order two. This includes the linear term on the spatial rows.

See `st:fm029-10:canonical-state`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.CanonicalSlab.State

open Weighted (MemSobolev JetIndex unweightedNorm)
open Iteration (size)
open Iteration.Commutator
open Sobolev (axis)
open EndWaves.Slab (gauge_smooth raw)

variable {L : Region} {r : ℕ}

def weight (r : ℕ) (u : SpatialVector → Reduction.State) :=
  (1 + size 2 u)^r * size r u

theorem weight_nonneg (r : ℕ) (u : SpatialVector → Reduction.State) :
    0 ≤ weight r u := by unfold weight size; positivity

theorem weighted_envelope {e : Slice L → SpatialVector → ℝ}
    (he : Envelope L r 0 1 (r+1) e) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : Slice L, MemSobolev ⊤ r Z.V →
      eLpNorm (e Z) 2 volume ≤ ENNReal.ofReal (C * weight r Z.V) := by
  induction he with
  | zero => exact ⟨0,le_rfl,fun _ _ => by simp⟩
  | @term ι inst β σ C hC hd hy hn hm =>
    have hne : (Finset.univ : Finset ι).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ]; exact hn)
    have hσ (i : ι) : σ i = 0 := by
      have hh := (Finset.single_le_sum (f := fun i => if σ i = 1 then (1:ℕ) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hy
      split at hh <;> omega
    let B := tameConstant r (Fintype.card ι)
    refine ⟨C * B.toReal,mul_nonneg hC ENNReal.toReal_nonneg,fun Z hf => ?_⟩
    have ht := tame_product (E := fun _ => Reduction.State) hne hr hd Z.smoothV hf
      (fun _ => ContinuousLinearMap.id ℝ Reduction.State)
      (fun _ _ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => (one_mul _).symm.le)
    have hx : monomial β σ Z =
        jetProduct Finset.univ β (fun _ => ContinuousLinearMap.id ℝ Reduction.State ∘ Z.V) := by
      funext x
      simp only [monomial,jetProduct,hσ]
      rfl
    change eLpNorm (C • monomial β σ Z) 2 volume ≤ _
    rw [hx,eLpNorm_const_smul,Real.enorm_of_nonneg hC,mul_assoc,ENNReal.ofReal_mul hC]
    apply mul_le_mul_right
    rw [Finset.card_univ] at ht
    apply ht.trans
    have ha : 1 ≤ 1 + size 2 Z.V := le_add_of_nonneg_right ENNReal.toReal_nonneg
    have hb : unweightedNorm ⊤ 2 Z.V ^ (Fintype.card ι - 1) ≤
        ENNReal.ofReal ((1 + size 2 Z.V)^r) := by
      rw [← ENNReal.ofReal_toReal (hf.lower_order hr).2.ne,← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
      apply ENNReal.ofReal_le_ofReal
      exact (pow_le_pow_left₀ ENNReal.toReal_nonneg
        (le_add_of_nonneg_left zero_le_one) _).trans
        (pow_le_pow_right₀ ha (by omega))
    rw [weight,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (tameConstant_finite _ _).ne,
      ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans ha) _),size,size,
      ENNReal.ofReal_toReal hf.2.ne,← mul_assoc]
    exact mul_le_mul_left (mul_le_mul_right hb _) _
  | add he hf h₁ h₂ =>
    obtain ⟨C,hC,hc⟩ := h₁
    obtain ⟨B,hB,hb⟩ := h₂
    refine ⟨C+B,add_nonneg hC hB,fun Z hZ => ?_⟩
    rw [Pi.add_apply,add_mul,ENNReal.ofReal_add (mul_nonneg hC (weight_nonneg _ _))
      (mul_nonneg hB (weight_nonneg _ _))]
    exact (eLpNorm_add_le (he.continuous Z).aestronglyMeasurable
      (hf.continuous Z).aestronglyMeasurable (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
        (add_le_add (hc Z hZ) (hb Z hZ))

/-- Keep each spatial row and replace only the zero row. -/
def correction (z : Reduction.E) : Reduction.Op :=
  Iteration.zeroTime + Reduction.timeRow.comp (EndWaves.Slab.gauge z)

theorem correction_smooth : ContDiffOn ℝ ∞ correction Reduction.domain :=
  (contDiffOn_const (c := Iteration.zeroTime)).add ((contDiffOn_const (c := Reduction.timeRow)).clm_comp gauge_smooth)

theorem corrected (h k : ConstraintFields.Field) (hp : ConstraintFields.Patch univ h k) :
    initial h k = fun x => correction (initialMetric h x) (raw h k x) := by
  funext x
  apply Reduction.state_ext
  intro i
  cases i using Fin.cases <;>
    simp [initial,correction,Reduction.row_timeRow,EndWaves.Slab.velocity_initial hp,raw]

theorem corrected_estimate (L : Region) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : Slice L, MemSobolev ⊤ r Z.V →
      let u := fun x => correction (Z.G x) (Z.V x)
      MemSobolev ⊤ r u ∧ size r u ≤ C * weight r Z.V := by
  have hc := fun Z : Slice L => smooth_coeff Z correction_smooth
  have h₀ (β : Weighted.Index) := (Bound.coefficient L correction_smooth β).mono
    (Nat.sub_le _ _) le_rfl (Nat.zero_le _) le_rfl
  have h₁ (α : JetIndex r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : Slice L, MemSobolev ⊤ r Z.V →
      eLpNorm (Mixed.derivs axis α.val (fun x => correction (Z.G x) (Z.V x))) 2 volume ≤
        ENNReal.ofReal (C * weight r Z.V) := by
    have hα := Weighted.mem_indices.mp α.property
    obtain ⟨e,he,h⟩ := (Bound.right_V L (n := 0) hc h₀ α.val).mono hα le_rfl le_rfl
      (Nat.add_le_add_right hα 1)
    obtain ⟨C,hC,hb⟩ := weighted_envelope he hr
    refine ⟨C,hC,fun Z hm => (eLpNorm_mono ?_).trans (hb Z hm)⟩
    exact fun x => (h Z x).trans (Real.le_norm_self _)
  choose C hC hb using h₁
  exact ⟨∑ α, C α,Finset.sum_nonneg fun α _ => hC α,fun Z hm =>
    collect ((hc Z).clm_apply Z.smoothV) (weight_nonneg r Z.V) C hC (fun α => hb α Z hm)⟩

end Curvature.Einstein.CanonicalSlab.State
