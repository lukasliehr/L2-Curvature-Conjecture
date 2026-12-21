import Curvature.Einstein.State.Commutator.Estimate

/-!
# Products in the initial gauge

For step 3 of `st:fe001-1:waves` the initial state is a smooth
coefficient of the metric applied linearly to a single state.
Differentiating a coefficient inserts another state factor. Thus
each term of the envelope has at least one factor, and only the
first field is needed.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Einstein.EndWaves.Slab

open Weighted (MemSobolev Index degree unweightedNorm euclideanConstant)
open Iteration (size)
open Iteration.Commutator
open Reduction (E State)

variable {L : Region} {p d : ℕ} {H : ℝ}

theorem envelope {e : Slice L → SpatialVector → ℝ} (he : Envelope L p 0 1 d e)
    (hp : 2 ≤ p) (H : ℝ) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ Z : Slice L, MemSobolev ⊤ p Z.V → size p Z.V ≤ H →
      eLpNorm (e Z) 2 volume ≤ B := by
  induction he with
  | zero => exact ⟨0,by simp,fun _ _ _ => by simp⟩
  | @term ι inst β σ C hC hd hy hn _ =>
    have hne : (Finset.univ : Finset ι).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
    have hσ (i : ι) : σ i = 0 := by
      have hh := (Finset.single_le_sum (f := fun j => if σ j = 1 then 1 else (0 : ℕ))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hy
      by_contra hn
      have hh' : σ i = 1 := by omega
      simp [hh'] at hh
    refine ⟨ENNReal.ofReal C * (euclideanConstant ^ Fintype.card ι *
      (ENNReal.ofReal H) ^ Fintype.card ι),?_,fun Z hv hs => ?_⟩
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top
        (ENNReal.pow_lt_top Weighted.euclideanConstant_finite)
        (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))
    let w := fun _ : ι => Z.V
    have hh : monomial β σ Z = jetProduct Finset.univ β w := by
      funext x
      simp only [monomial,jetProduct,hσ]
      rfl
    change eLpNorm (C • monomial β σ Z) 2 volume ≤ _
    rw [hh,eLpNorm_const_smul,Real.enorm_of_nonneg hC]
    apply mul_le_mul_right
    obtain ⟨c,hc,h⟩ := mixed_product (E := fun _ => State) (w := w) hne hp hd
      (fun _ _ => Z.smoothV) (fun _ _ => hv)
    rw [Finset.card_univ] at h
    apply h.trans
    apply mul_le_mul_right
    have h₀ : unweightedNorm ⊤ p Z.V ≤ ENNReal.ofReal H :=
      (ENNReal.ofReal_toReal hv.2.ne).symm.trans_le (ENNReal.ofReal_le_ofReal hs)
    calc
      _ ≤ ∏ _i : ι, ENNReal.ofReal H := by
        refine Finset.prod_le_prod' fun i hi => ?_
        have hci := (Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) hi).trans hc
        exact (Extension.Classical.Boundary.unweighted_mono _ _ (by omega : 2+c i ≤ p)).trans h₀
      _ = _ := by rw [Finset.prod_const,Finset.card_univ]
  | add he hf h₁ h₂ =>
    obtain ⟨A,hA,h⟩ := h₁
    obtain ⟨B,hB,k⟩ := h₂
    exact ⟨A+B,ENNReal.add_lt_top.mpr ⟨hA,hB⟩,fun Z hv hh =>
      (eLpNorm_add_le (he.continuous Z).aestronglyMeasurable
        (hf.continuous Z).aestronglyMeasurable (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
        (add_le_add (h Z hv hh) (k Z hv hh))⟩

theorem gauge_bound {A : E → State →L[ℝ] E} (hA : ContDiffOn ℝ ∞ A Reduction.domain)
    (L : Region) (hp : 2 ≤ p) (H : ℝ) {α : Index} (hα : degree α ≤ p) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ Z : Slice L, MemSobolev ⊤ p Z.V → size p Z.V ≤ H →
      eLpNorm (Mixed.derivs Sobolev.axis α (fun x => A (Z.G x) (Z.V x))) 2 volume ≤ B := by
  have hc := fun Z : Slice L => smooth_coeff Z hA
  have h₀ (β : Index) := (Bound.coefficient L hA β).mono (Nat.sub_le _ _) le_rfl
    (Nat.zero_le _) le_rfl
  obtain ⟨e,he,h⟩ := (Bound.right_V L (n := 0) hc h₀ α).mono hα le_rfl le_rfl le_rfl
  obtain ⟨B,hB,hb⟩ := envelope he hp H
  refine ⟨B,hB,fun Z hv hs => (eLpNorm_mono ?_).trans (hb Z hv hs)⟩
  intro x
  exact (h Z x).trans (Real.le_norm_self _)

end Curvature.Einstein.EndWaves.Slab
