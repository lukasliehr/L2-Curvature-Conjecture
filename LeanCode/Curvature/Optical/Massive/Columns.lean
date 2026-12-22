import Curvature.Optical.Massive.Data.Index
import Curvature.Sharp.HeatComparison
import Curvature.Sharp.EnvelopeSum

/-!
# Summing bounds for time-dependent blocks

Lemma 76.11 (`st:ff110-1:columns`). The time L² estimate takes
an almost-everywhere bound. A literal supremum uses all the time
values. Infinite entries and empty finite lists are allowed.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Real
noncomputable section

namespace Curvature.Optical.Massive

open Heat.Parameter (Time completed)
open Sharp.HeatComparison (timeNorm timeNorm_eq time_preserves literal_preserves)
open Hodge (intervalMeasure)

variable {s : ℝ} {ι : Type*} [Fintype ι]

def Z (q : Mode) (a : ℕ → Time s → ℝ≥0∞) := ∑' j, T q (a j)

def Dominated (q : Mode) (f g : Time s → ℝ≥0∞) : Prop :=
  match q with
  | .two => f ≤ᵐ[intervalMeasure s] g
  | .sup => ∀ t, f t ≤ g t

theorem T_mono (q : Mode) {f g : Time s → ℝ≥0∞} (h : Dominated q f g) : T q f ≤ T q g := by
  cases q with
  | two =>
    refine eLpNorm_mono_enorm_ae ?_
    exact (show f ≤ᵐ[intervalMeasure s] g from h).mono fun _ ht => by simpa using ht
  | sup => exact iSup_mono h

theorem Z_mono (q : Mode) {a b : ℕ → Time s → ℝ≥0∞} (h : ∀ j t, a j t ≤ b j t) :
    Z q a ≤ Z q b := by
  refine ENNReal.tsum_le_tsum fun j => T_mono q ?_
  cases q with
  | two => exact Eventually.of_forall (h j)
  | sup => exact h j

theorem T_row (q : Mode) {a : Time s → ℝ≥0∞} {b : ℕ → Time s → ℝ≥0∞}
    {m : ℕ → ℝ≥0∞} (hb : ∀ k, Measurable[completed s,_] (b k))
    (h : Dominated q a (fun t => ∑' k, m k * b k t)) :
    T q a ≤ ∑' k, m k * T q (b k) := by
  cases q with
  | sup => exact literal_preserves a b m (fun _ => trivial) h
  | two =>
    let g (t : Time s) := ∑' k, m k * b k t
    have hg : Measurable[completed s,_] g := by
      letI : MeasurableSpace (Time s) := completed s
      exact Measurable.tsum fun k => measurable_const.mul (hb k)
    refine (T_mono .two h).trans ?_
    have he := time_preserves (T := s) (q := 2) (by norm_num) g b m hb (fun _ => le_rfl)
    rw [timeNorm_eq hg] at he
    simp_rw [fun k => timeNorm_eq (q := 2) (hb k)] at he
    exact he

theorem columns (q : Mode) {a b : ℕ → Time s → ℝ≥0∞} {m : ℕ → ℕ → ℝ≥0∞} {B : ℝ≥0∞}
    (hm : ∀ k, (∑' j, m j k) ≤ B) (hb : ∀ k, Measurable[completed s,_] (b k))
    (h : ∀ j, Dominated q (a j) (fun t => ∑' k, m j k * b k t)) :
    Z q a ≤ B * Z q b := by
  refine (ENNReal.tsum_le_tsum (fun j => T_row q (m := m j) hb (h j))).trans ?_
  rw [ENNReal.tsum_comm,Z,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left (hm k) _

theorem half_column (k : ℕ) :
    (∑' j : ℕ, ENNReal.ofReal ((2:ℝ) ^ (-|(j:ℝ)-(k:ℝ)| / 2))) ≤
      ENNReal.ofReal (3 + 2 * √2) := by
  simpa only [Sharp.envelopeKernel_apply,Int.cast_sub,Int.cast_natCast] using
    Sharp.envelopeKernel_column k

theorem T_sum (q : Mode) (a : ι → Time s → ℝ≥0∞)
    (ha : ∀ i, Measurable[completed s,_] (a i)) :
    T q (fun t => ∑ i, a i t) ≤ ∑ i, T q (a i) := by
  cases q with
  | sup =>
    refine iSup_le fun t => Finset.sum_le_sum fun i _ => ?_
    exact le_iSup (a i) t
  | two =>
    have hh (i : ι) : AEMeasurable (a i) (intervalMeasure s) :=
      (show NullMeasurable (a i) (intervalMeasure s) from ha i).aemeasurable
    have he := eLpNorm_sum_le (s := Finset.univ)
      (fun i _ => (hh i).aestronglyMeasurable) (by norm_num : (1:ℝ≥0∞) ≤ 2)
    simpa only [T_two,← Finset.sum_apply] using he

def squareSum (a : ι → ℕ → Time s → ℝ≥0∞) (j : ℕ) (t : Time s) :=
  (∑ i, a i j t ^ 2) ^ (1/2:ℝ)

theorem list_bounds (q : Mode) (a : ι → ℕ → Time s → ℝ≥0∞)
    (ha : ∀ i j, Measurable[completed s,_] (a i j)) :
    (∀ i, Z q (a i) ≤ Z q (squareSum a)) ∧
    Z q (squareSum a) ≤ Z q (fun j t => ∑ i, a i j t) ∧
    Z q (fun j t => ∑ i, a i j t) ≤ ∑ i, Z q (a i) := by
  have he (x : ℝ≥0∞) : (x^2) ^ (1/2:ℝ) = x := by
    rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
    norm_num
  refine ⟨fun i => Z_mono q fun j t => ?_,Z_mono q fun j t => ?_,?_⟩
  · exact (he _).symm.trans_le (ENNReal.rpow_le_rpow
      (Finset.single_le_sum (f := fun l => a l j t ^ 2) (fun _ _ => bot_le) (Finset.mem_univ i))
      (by norm_num))
  · exact (ENNReal.rpow_le_rpow (Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (f := fun l => a l j t) (fun _ _ => bot_le))
      (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (he _)
  · refine (ENNReal.tsum_le_tsum (fun j => T_sum q (fun i => a i j) (fun i => ha i j))).trans_eq ?_
    simpa only [tsum_fintype,Z] using
      ENNReal.tsum_comm (f := fun j i => T q (a i j))

end Curvature.Optical.Massive
