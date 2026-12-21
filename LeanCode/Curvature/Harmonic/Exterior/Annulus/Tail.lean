import Curvature.Harmonic.Exterior.Induction.Basic
import Curvature.Harmonic.Exterior.Low.Arrays

/-!
# From scalar exterior estimates to ordered Hilbert norms

For `st:a3-harmonic-order:coordinates`, projecting a differentiated
array onto a scalar entry agrees a.e. with differentiating that entry
by uniqueness of weak derivatives. Sum squares over the finite family
of entries and words, without any dependence on the exterior radius.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart

open Calculus.ProductDerivative (Component Field Word ordered)
open Weighted (exterior vol Region StringIndex)
open Extension.Ball.Density (D₁)
open RicciCoordinates (Mat coord)
open LimitNotation (classicalArray)

namespace Tail

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Fintype ι] {Ω : Region} {f : X → E} {q : ℕ} {D : ℝ}

def cost (ι : Type*) [Fintype ι] (q : ℕ) (D : ℝ) : ℝ≥0∞ :=
  (∑ j : Fin (q+1), ∑ _ : StringIndex j.val × ι, ENNReal.ofReal D ^ 2) ^ (1 / 2 : ℝ)

theorem cost_finite (ι : Type*) [Fintype ι] (q : ℕ) (D : ℝ) : cost ι q D < ⊤ := by
  rw [cost,ENNReal.rpow_lt_top_iff_of_pos (by norm_num)]
  exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.sum_lt_top.mpr fun _ _ => by finiteness

theorem bound (hf : ContDiffOn ℝ ∞ f Ω) (L : ι → E →L[ℝ] ℝ)
    (hL : ∀ z, ‖z‖ ^ 2 = ∑ i, ‖L i z‖ ^ 2)
    (hc : ∀ i, ∀ I : Word, I.length ≤ q →
      eLpNorm (ordered I (L i ∘ f)) 2 (vol Ω) ≤ ENNReal.ofReal D) :
    hnorm Ω q f ≤ cost ι q D := by
  apply Weighted.le_of_sq_eNorm
  rw [hnorm_classical_sq hf,cost,one_div,← ENNReal.rpow_two (x := _ ^ (_:ℝ)),
    ENNReal.rpow_inv_rpow two_ne_zero]
  refine Finset.sum_le_sum fun j _ => ?_
  let B (p : StringIndex j.val × ι) (x : X) := L p.2 (classicalArray j.val f x p.1)
  have he (p : StringIndex j.val × ι) :
      AEStronglyMeasurable (B p) (vol Ω) ∧ eLpNorm (B p) 2 (vol Ω) ≤ ENNReal.ofReal D := by
    have hu := hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j.val)
    have h₁ := (LimitNotation.classicalArray_weak hu le_rfl p.1).postcomp (L p.2)
    have h₂ := LimitNotation.classicalArray_weak ((L p.2).contDiff.comp_contDiffOn hu) le_rfl p.1
    refine ⟨h₁.target.aestronglyMeasurable,?_⟩
    have h' : B p =ᵐ[vol Ω] ordered (List.ofFn p.1) (L p.2 ∘ f) := h₁.unique h₂
    rw [eLpNorm_congr_ae h']
    exact hc p.2 _ (by rw [List.length_ofFn]; exact Nat.le_of_lt_succ j.isLt)
  have hm (p) : AEMeasurable (fun x => ‖B p x‖ₑ ^ 2) (vol Ω) :=
    (he p).1.enorm.pow_const _
  have hx (x : X) : ‖classicalArray j.val f x‖ₑ ^ 2 = ∑ p, ‖B p x‖ₑ ^ 2 := by
    simp only [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
    exact congrArg ENNReal.ofReal (Finset.sum_congr rfl fun _ _ => hL _)
  rw [Weighted.eLpNorm_two_sq]
  simp_rw [hx]
  rw [lintegral_finsetSum' _ (fun p _ => hm p)]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← Weighted.eLpNorm_two_sq]
  exact pow_le_pow_left₀ zero_le (he p).2 _

abbrev P := Fin 3 × Fin 3

theorem matrix_sq (A : Mat 3) : ‖A‖ ^ 2 = ∑ p : P, ‖coord p.1 p.2 A‖ ^ 2 := by
  rw [frobenius_norm_sq,Fintype.sum_prod_type]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

def proj (p : Fin 3 × P) : Sobolev.Gradient 3 (Mat 3) →L[ℝ] ℝ :=
  (coord p.2.1 p.2.2).comp (PiLp.proj 2 (fun _ : Fin 3 => Mat 3) p.1)

theorem first_sq (u : Sobolev.Gradient 3 (Mat 3)) :
    ‖u‖ ^ 2 = ∑ p, ‖proj p u‖ ^ 2 := by
  rw [Sobolev.gradient_norm_sq,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => matrix_sq (u i)

end Tail

theorem tail_bound (q : ℕ) {D : ℝ} (_hd : 0 < D) : ∃ K : ℝ, 0 < K ∧
    ∀ {T : ℝ} {G J : Field}, ContDiffOn ℝ ∞ G (exterior T) →
      ContDiffOn ℝ ∞ J (exterior T) → Control G J q T D →
      hnorm (exterior T) q (D₁ G) + hnorm (exterior T) q J ≤ ENNReal.ofReal K := by
  let C := Tail.cost (Fin 3 × Tail.P) q D + Tail.cost Tail.P q D
  have hc : C < ⊤ := ENNReal.add_lt_top.mpr ⟨Tail.cost_finite _ _ _,Tail.cost_finite _ _ _⟩
  refine ⟨C.toReal+1,by positivity,fun {T G J} hG hJ h => ?_⟩
  have hg := Tail.bound (q := q) (D := D) (first_smooth hG) Tail.proj Tail.first_sq
    (fun p => h (.metric p.1 p.2.1 p.2.2))
  have hj := Tail.bound (q := q) (D := D) hJ (fun p : Tail.P => coord p.1 p.2)
    Tail.matrix_sq (fun p => h (.second p.1 p.2))
  refine (add_le_add hg hj).trans ?_
  exact (ENNReal.ofReal_toReal hc.ne).symm.le.trans (ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_right zero_le_one))

end Curvature.Harmonic.ExteriorChart
