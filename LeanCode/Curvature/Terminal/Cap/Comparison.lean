import Curvature.Terminal.Setting
import Curvature.Weighted.Anchored.Arrays
import Curvature.Registration.FamilyBackground

/-!
# Passing from ordered arrays to the terminal component sums

Lemma 125.6. A multi-index is counted once, whereas each ordered
array may have repeated representatives for it. In either convention
the Frobenius sum uses all nine entries of a symmetric matrix.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal
open Harmonic (X)
open Harmonic.ExteriorChart (hnorm)
open Weighted (LocalSobolev unweightedNorm unweightedSq JetIndex vol)

variable {s : ℕ} {r : ℝ} {Ω : Weighted.Region}

theorem scalar_comparison {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : X → E} (hf : LocalSobolev Ω s f) :
    unweightedNorm Ω s f ≤ hnorm Ω s f := by
  have he : Weighted.normAt (fun _ => 1) Ω s 0 f = unweightedNorm Ω s f := by
    change (∑ α : JetIndex s, eLpNorm (fun x => (1:ℝ) ^ Weighted.exponent 0 α.val •
      Weighted.derivative Ω α.val f x) 2 (vol Ω) ^ 2) ^ (1 / 2 : ℝ) = _
    simp [unweightedNorm,unweightedSq]
  rw [← he]
  exact (Weighted.ordered_comparison hf 0 measurable_const).1

private theorem component_sum {a : Pair → ℝ≥0∞} {B : ℝ≥0∞} (hb : B < ⊤)
    (he : ∑ i, a i ^ 2 = B ^ 2) : (∑ i, a i) ≤ 3 * B := by
  have hf (i) (hi : i ∈ Finset.univ) : a i ^ 2 < ⊤ :=
    (Finset.single_le_sum (f := fun i => a i ^ 2) (fun _ _ => zero_le) hi).trans_lt
      (he.trans_lt (ENNReal.pow_lt_top_iff.mpr (Or.inl hb)))
  have ha (i) (hi : i ∈ Finset.univ) := (ENNReal.pow_lt_top_iff.mp (hf i hi)).resolve_right
    (by decide)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Pair => (1:ℝ)) (fun i => (a i).toReal)
  have hsq : ∑ i, (a i).toReal ^ 2 = B.toReal ^ 2 := by
    rw [← ENNReal.toReal_pow,← he,ENNReal.toReal_sum (fun i hi => (hf i hi).ne)]
    simp
  simp only [one_mul,one_pow,hsq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hc
  rw [← ENNReal.toReal_le_toReal (ENNReal.sum_lt_top.mpr ha).ne
    (ENNReal.mul_ne_top (by norm_num) hb.ne),ENNReal.toReal_sum (fun i hi => (ha i hi).ne),
    ENNReal.toReal_mul,ENNReal.toReal_ofNat]
  apply le_of_sq_le_sq _ (by positivity)
  norm_num [Pair,Spatial] at hc
  nlinarith

local instance : InnerProductSpace ℝ Block := Harmonic.InteriorHessian.frobeniusInner 3

theorem matrix_comparison {A : X → Block} (ha : LocalSobolev (Weighted.ball r) s A)
    (hf : unweightedNorm (Weighted.ball r) s A < ⊤) :
    H s r (matrix A) ≤ 3 * unweightedNorm (Weighted.ball r) s A := by
  refine component_sum hf ?_
  simp only [Weighted.unweightedNorm_sq]
  rw [Weighted.unweightedSq_coordinates Weighted.Anchored.matrixBasis ha]
  rfl

end Curvature.Terminal
