import Curvature.Weighted.MetricGradients.Ordered
import Curvature.Harmonic.LimitNotation.Norms

/-!
# Ordered unweighted Hilbert norms

The ordered arrays on an open domain use one slot per derivative
word. Finiteness of their square sum gives an actual weak jet in
the Hilbert space of Definition 17.34.

See `st:fd019-4:weighted-low`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart

open Weighted (MemWeighted MemSobolev LocalSobolev Region vol weightedNorm exterior ordered
  orderedAt ordered_weak ordered_weight_comparison weight weight_ge_one)
open LimitNotation (classicalArray)
open Extension.Ball.Density (D₁ D₂)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Region} {q j : ℕ} {u : X → E}

def hnorm (Ω : Region) (q : ℕ) (u : X → E) : ℝ≥0∞ :=
  orderedAt (fun _ => 1) Ω q 0 u

theorem hnorm_sq (Ω : Region) (q : ℕ) (u : X → E) :
    hnorm Ω q u ^ 2 = ∑ j : Fin (q+1), eLpNorm (ordered Ω j.val u) 2 (vol Ω) ^ 2 := by
  rw [hnorm,orderedAt,one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero]
  simp

theorem ordered_le_hnorm (u : X → E) (Ω : Region) (hj : j ≤ q) :
    eLpNorm (ordered Ω j u) 2 (vol Ω) ≤ hnorm Ω q u := by
  apply Weighted.le_of_sq_eNorm
  rw [hnorm_sq]
  let a : Fin (q+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  have he := Finset.single_le_sum (f := fun i : Fin (q+1) => eLpNorm (ordered Ω i.val u) 2 (vol Ω) ^ 2)
    (fun _ _ => zero_le) (Finset.mem_univ a)
  exact he

variable [CompleteSpace E]

theorem ordered_classical (hs : ContDiffOn ℝ ∞ u Ω) (j : ℕ) :
    ordered Ω j u =ᵐ[vol Ω] classicalArray j u := by
  have hh := hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)
  have he (σ : Weighted.StringIndex j) :=
    (ordered_weak (Weighted.classical_localSobolev hh) le_rfl σ).unique
      (LimitNotation.classicalArray_weak hh le_rfl σ)
  filter_upwards [ae_all_iff.mpr he] with x hx using PiLp.ext (fun σ => hx σ)

theorem hnorm_classical_sq (hs : ContDiffOn ℝ ∞ u Ω) (q : ℕ) :
    hnorm Ω q u ^ 2 = ∑ j : Fin (q+1), eLpNorm (classicalArray j.val u) 2 (vol Ω) ^ 2 := by
  rw [hnorm_sq]
  exact Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (eLpNorm_congr_ae (ordered_classical hs j))

theorem memSobolev_of_hnorm (hs : ContDiffOn ℝ ∞ u Ω) (hf : hnorm Ω q u < ⊤) :
    MemSobolev Ω q u := by
  have hl := Weighted.classical_localSobolev (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl q))
  refine ⟨hl,lt_of_le_of_lt ?_ hf⟩
  have he := (Weighted.ordered_comparison hl 0 (b := fun _ => 1) measurable_const).1
  have hh : Weighted.normAt (fun _ => 1) Ω q 0 u = Weighted.unweightedNorm Ω q u := by
    change (∑ a : Weighted.JetIndex q, eLpNorm (fun x =>
      (1:ℝ) ^ Weighted.exponent 0 a.val • Weighted.derivative Ω a.val u x) 2 (vol Ω) ^ 2) ^
      (1/2:ℝ) = _
    simp only [Real.one_rpow,one_smul]
    rfl
  rw [hh] at he
  exact he

theorem exists_hilbertJet (hl : LocalSobolev Ω q u) (hf : hnorm Ω q u < ⊤) :
    ∃ z : Wkp E Ω q 2, jetValue z.val =ᵐ[vol Ω] u ∧
      ENNReal.ofReal ‖hilbertJet z.val‖ = hnorm Ω q u := by
  have hm (j : Fin (q+1)) : MemLp (ordered Ω j.val u) 2 (vol Ω) :=
    ⟨(hl.ordered_local (Nat.le_of_lt_succ j.isLt)).aestronglyMeasurable,
      (ordered_le_hnorm u Ω (Nat.le_of_lt_succ j.isLt)).trans_lt hf⟩
  let z : WeakJet E Ω q 2 := fun j => (hm j).toLp _
  have he (j : Fin (q+1)) : (z j : X → Array E j.val) =ᵐ[vol Ω] ordered Ω j.val u :=
    (hm j).coeFn_toLp
  have hv : jetValue z =ᵐ[vol Ω] u := by
    filter_upwards [he 0] with x hx
    rw [jetValue,hx]
    exact Weighted.ordered_zero _ _ _ _
  have hz : IsWeakJet z := by
    intro j σ
    exact (ordered_weak hl (Nat.le_of_lt_succ j.isLt) σ).congr hv.symm
      ((he j).mono fun _ h => congrArg (fun v => v σ) h.symm)
  refine ⟨⟨z,hz⟩,hv,?_⟩
  change ENNReal.ofReal ‖hilbertJet z‖ = _
  apply le_antisymm <;> apply Weighted.le_of_sq_eNorm <;>
    rw [← ENNReal.ofReal_pow (norm_nonneg _),hilbert_sq,hnorm_sq,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  · exact Finset.sum_le_sum fun j _ => le_of_eq (by
      rw [ENNReal.ofReal_pow (norm_nonneg _),show ‖z j‖ = _ from Lp.norm_toLp _ _,
        ENNReal.ofReal_toReal (hm j).2.ne])
  · exact Finset.sum_le_sum fun j _ => le_of_eq (by
      rw [ENNReal.ofReal_pow (norm_nonneg _),show ‖z j‖ = _ from Lp.norm_toLp _ _,
        ENNReal.ofReal_toReal (hm j).2.ne])

end Curvature.Harmonic.ExteriorChart
