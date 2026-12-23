import Curvature.Recovery.ArrayDual.Dual
import Curvature.Recovery.ArrayDual.Tables
import Curvature.Strategy.Framed.Estimates.Rules

/-!
# Bounds in the scalar dual norm

For `st:fd171-2:principal` and `st:fd171-2:laplacian`. A bound in `L²_t Ḣ⁻¹` passes to finite sums
and real multiples. It holds for products in `L²_t L^(6/5)`, for single frame derivatives of
functions in `L²` and for the leaf divergence of a field in `L²`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint ChartSpace)
open Framed (len len_nonneg)
open GlobalChart (sobolevFactor)
open ReferenceLapse (one_le_sobolev)

variable {s a b c : ℝ} {h p : ℝ≥0∞} {ι : Type*} [Fintype ι]

/-! ### Mixed norms -/

namespace MixedBound

variable {B : Fields s} {f g : ChartPoint → ℝ}

theorem congr (H : MixedBound B h p f a) (he : ∀ y ∈ slab s, g y = f y) :
    MixedBound B h p g a :=
  ⟨H.cont.congr he,H.nonneg,(Fields.mixed_mono fun y hy => by
    rw [Fields.len_unit,Fields.len_unit,he y hy]).trans H.le⟩

theorem sum (hB : B.MetricFamily) {F : ι → ChartPoint → ℝ} {e : ι → ℝ}
    (H : ∀ i, MixedBound B h p (F i) (e i)) (hp : 1 ≤ p) (hh : 1 ≤ h) :
    MixedBound B h p (fun y => ∑ i, F i y) (∑ i, e i) where
  cont := continuousOn_finsetSum _ fun i _ => (H i).cont
  nonneg := Finset.sum_nonneg fun i _ => (H i).nonneg
  le := by
    refine (hB.mixed_sum (Q := fun i (_ : Unit) => F i)
      (fun i => .of_continuous fun _ => (H i).cont) (fun y _ => ?_) hp hh).trans ?_
    · rw [Fields.len_unit]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [Fields.len_unit]
    · rw [ENNReal.ofReal_sum_of_nonneg fun i _ => (H i).nonneg]
      exact Finset.sum_le_sum fun i _ => (H i).le

theorem scale (hB : B.MetricFamily) (H : MixedBound B h p f a) (hh : h ≠ 0) (c : ℝ) :
    MixedBound B h p (fun y => c * f y) (|c| * a) :=
  H.coefficient hB hh continuousOn_const (abs_nonneg c) fun _ _ => le_rfl

/-- One entry of an array. -/
theorem entry {U : ι → ChartPoint → ℝ} (hU : ∀ i, ContinuousOn (U i) (slab s)) (ha : 0 ≤ a)
    (H : B.mixed h p U ≤ ENNReal.ofReal a) (i : ι) : MixedBound B h p (U i) a :=
  .of_len (hU i) ha H fun y _ => Fields.entry_le_len U i y

end MixedBound

/-- A fixed combination of the members of a family. -/
theorem FamilyBound.combination {B : Fields s} (hB : B.MetricFamily) {S : Connection.Family}
    (H : FamilyBound B S h p a) (hp : 1 ≤ p) (hh : 1 ≤ h) (c : S.Index → ℝ) :
    MixedBound B h p (fun y => ∑ i, c i * B.value S i y) ((∑ i, |c i|) * a) := by
  rw [Finset.sum_mul]
  exact .sum hB (fun i => (H i).scale hB (zero_lt_one.trans_le hh).ne' (c i)) hp hh

/-! ### The dual norm -/

/-- A continuous scalar on the slab with a bound in `L²_t Ḣ⁻¹`. -/
structure DualBound (B : Fields s) (Q : ChartPoint → ℝ) (c : ℝ) : Prop where
  cont : ContinuousOn Q (slab s)
  nonneg : 0 ≤ c
  le : B.mixedDual Q ≤ ENNReal.ofReal c

namespace DualBound

variable {B : Fields s} {Q Q' : ChartPoint → ℝ}

theorem congr (H : DualBound B Q a) (he : ∀ y ∈ slab s, Q' y = Q y) : DualBound B Q' a :=
  ⟨H.cont.congr he,H.nonneg,(Fields.mixedDual_mono fun t ht => (Fields.scalarDual_congr
    fun x => he (t,x) ⟨ht,mem_univ x⟩).le).trans H.le⟩

theorem weaken (H : DualBound B Q a) (hab : a ≤ b) : DualBound B Q b :=
  ⟨H.cont,H.nonneg.trans hab,H.le.trans (ENNReal.ofReal_le_ofReal hab)⟩

theorem sum (hB : B.MetricFamily) {F : ι → ChartPoint → ℝ} {e : ι → ℝ}
    (H : ∀ i, DualBound B (F i) (e i)) : DualBound B (fun y => ∑ i, F i y) (∑ i, e i) where
  cont := continuousOn_finsetSum _ fun i _ => (H i).cont
  nonneg := Finset.sum_nonneg fun i _ => (H i).nonneg
  le := by
    refine (hB.mixedDual_sum_le Finset.univ fun i => (H i).cont).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => (H i).nonneg]
    exact Finset.sum_le_sum fun i _ => (H i).le

theorem scale (hB : B.MetricFamily) (H : DualBound B Q a) (c : ℝ) :
    DualBound B (fun y => c * Q y) (|c| * a) where
  cont := continuousOn_const.mul H.cont
  nonneg := mul_nonneg (abs_nonneg c) H.nonneg
  le := by
    rw [hB.mixedDual_smul c,ENNReal.ofReal_mul (abs_nonneg c)]
    exact mul_le_mul_right H.le _

theorem add (hB : B.MetricFamily) (H : DualBound B Q a) (H' : DualBound B Q' b) :
    DualBound B (fun y => Q y + Q' y) (a + b) := by
  have h := sum hB (F := ![Q,Q']) (e := ![a,b]) (Fin.forall_fin_two.mpr ⟨H,H'⟩)
  simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using h

theorem sub (hB : B.MetricFamily) (H : DualBound B Q a) (H' : DualBound B Q' b) :
    DualBound B (fun y => Q y - Q' y) (a + b) := by
  refine ((H.add hB (H'.scale hB (-1))).weaken (by norm_num)).congr fun y _ => ?_
  ring

end DualBound

namespace LowForcingData

variable {Λ L S m : ℝ} (D : LowForcingData Λ L S m) {Q G : ChartPoint → ℝ}

theorem dual_source (hQ : ContDiffOn ℝ ∞ Q (slab S)) (H : MixedBound D.toFields 2 (6/5) Q a) :
    DualBound D.toFields Q (sobolevFactor Λ ^ 2 * a) :=
  ⟨hQ.continuousOn,mul_nonneg (sq_nonneg _) H.nonneg,by
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    exact (D.dual_estimates.1 Q hQ).trans (mul_le_mul_right H.le _)⟩

theorem dual_frame (hG : ContDiffOn ℝ ∞ G (slab S)) (H : MixedBound D.toFields 2 2 G a)
    (i : Fin 3) : DualBound D.toFields (D.ds G i) ((1 + √3 * sobolevFactor Λ ^ 3) * a) := by
  have h₁ : 1 ≤ sobolevFactor Λ := one_le_sobolev D.one_le_Λ
  have h₀ : 0 ≤ 1 + √3 * sobolevFactor Λ ^ 3 := by positivity
  refine ⟨(D.ds_smooth hG i).continuousOn,mul_nonneg h₀ H.nonneg,?_⟩
  rw [ENNReal.ofReal_mul h₀]
  exact (D.dual_estimates.2.2 G hG i).trans (mul_le_mul' D.dual_factor H.le)

theorem dual_divergence {Y : ChartPoint → ChartSpace} (hY : ContDiffOn ℝ ∞ Y (slab S))
    (hc : ContinuousOn (D.leafDivergence Y) (slab S)) (ha : 0 ≤ a)
    (H : D.mixed 2 2 (fun _ : Unit => D.tangentLength Y) ≤ ENNReal.ofReal a) :
    DualBound D.toFields (D.leafDivergence Y) a :=
  ⟨hc,ha,(D.dual_estimates.2.1 Y hY).trans H⟩

/-- The norm in `L²` of the leaves from the spacetime norm. -/
theorem bulk_mixed {U : ι → ChartPoint → ℝ} (hU : ∀ i, ContinuousOn (U i) (slab S))
    (H : D.bulk U ≤ ENNReal.ofReal a) : D.mixed 2 2 U ≤ ENNReal.ofReal (√2 * a) := by
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
  exact (D.compared.bulk_bounds (.of_continuous hU)).2.trans (mul_le_mul_right H _)

end LowForcingData

end Curvature.Optical.Lapse
