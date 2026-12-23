import Curvature.Optical.Alignment.Data
import Curvature.Optical.Lapse.Leaf.Norms
import Curvature.Strategy.Provisional.Ordinary.LapseArrays

/-!
# The frame rows of prefix inputs on every slice

For Lemma `st:fd152-4:alignment`. The ordered spatial connection arrays `(A_j)_{li}` and
`(A_0)_{li}` and their frame derivatives select entries of the full connection arrays, which are
`√2` times as long as the arrays of the independent pairs by skew symmetry. The bounds (B3) and (B4)
hold for almost every time and by continuity on every slice, so the frame rows of the alignment data
hold with the bound `√2 m ≤ 2η`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Strategy.Provisional

open Bel (ChartPoint)
open Connection (sign)
open Initial.Annulus (CutoffInput Parameters)
open Optical.Alignment (sliceNorm spatialArray temporalArray)
open Optical.Lapse (Framed slab)
open Optical.Lapse.Framed (Lowered len sum_pairs)

variable {S : ℝ} {B : Framed S}

/-- The spatial entries of a skew array are part of its square sum. -/
theorem skew_entries {F : Fin 4 → Fin 4 → ℝ} (hF : ∀ i j, F i j = -F j i) :
    ∑ a : Fin 3 × Fin 3, F a.1.succ a.2.succ ^ 2 ≤ 2 * ∑ a : Pair, F a.val.1 a.val.2 ^ 2 := by
  rw [← sum_pairs F hF,Fintype.sum_prod_type,Fintype.sum_prod_type,Fin.sum_univ_succ (n := 3)]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_le_sum fun i _ => ?_)
  rw [Fin.sum_univ_succ (n := 3)]
  exact le_add_of_nonneg_left (sq_nonneg _)

variable (B) in
/-- The lowered connection of one direction. -/
theorem conn_lowered (μ : Fin 4) :
    Lowered S (fun a z => sign a.1 * B.conn μ a.1 a.2 z) (B.conn μ) :=
  ⟨B.conn_smooth μ,fun _ hz => B.conn_skew hz μ,fun _ _ _ => rfl⟩

private theorem root_two {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (h : ∑ i, a i ^ 2 ≤ 2 * ∑ i, b i ^ 2) : √(∑ i, a i ^ 2) ≤ √2 * √(∑ i, b i ^ 2) := by
  rw [← Real.sqrt_mul zero_le_two]
  exact Real.sqrt_le_sqrt h

section Lengths
variable {z : ChartPoint} (hz : z ∈ slab S)
include hz

theorem spatialArray_len : len (spatialArray B.toFields) z ≤ √2 * len B.pairs z := by
  refine root_two ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => skew_entries (F := fun α β => B.conn j.succ α β z)
    (B.conn_skew hz j.succ)

theorem temporalArray_len : len (temporalArray B.toFields) z ≤ √2 * len B.pairs₀ z :=
  root_two (skew_entries (F := fun α β => B.conn 0 α β z) (B.conn_skew hz 0))

theorem d_spatialArray_len :
    len (B.d (spatialArray B.toFields)) z ≤ √2 * len (B.d B.pairs) z := by
  refine root_two ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => skew_entries
    (((conn_lowered B j.succ).deriv B (B.e_smooth i.succ)).skew z hz)

theorem d_temporalArray_len :
    len (B.d (temporalArray B.toFields)) z ≤ √2 * len (B.d B.pairs₀) z := by
  refine root_two ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => skew_entries
    (((conn_lowered B 0).deriv B (B.e_smooth i.succ)).skew z hz)

end Lengths

/-- A pointwise factor bounds the slice norms by the essential supremum over the slices. -/
theorem sliceNorm_le {ι κ : Type*} [Fintype ι] [Fintype κ] {U : ι → ChartPoint → ℝ}
    {W : κ → ChartPoint → ℝ} (hW : ∀ i, ContDiffOn ℝ ∞ (W i) (slab S))
    (h : ∀ z ∈ slab S, len U z ≤ √2 * len W z) {p : ℝ} (hp : 1 ≤ p) {t : ℝ} (ht : t ∈ Icc 0 S) :
    sliceNorm B.toFields t (ENNReal.ofReal p) U ≤
      ENNReal.ofReal √2 * B.mixed ⊤ (ENNReal.ofReal p) W := by
  refine le_trans ?_ (mul_le_mul_right (B.leaf_bound (fun i => (hW i).continuousOn) hp ht) _)
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) _
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact h (t,x) ⟨ht,mem_univ _⟩

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {d : ℝ} {P : Preparation p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes}
    (I : ProvisionalData P D hs S d z) {t : ℝ} (ht : t ∈ Icc 0 S)
include ht

/-- The rows of the spatial and temporal connection arrays on the slice at any time. -/
theorem ProvisionalData.frame_rows :
    sliceNorm I.toFields t 2 (spatialArray I.toFields) +
      sliceNorm I.toFields t 2 (I.d (spatialArray I.toFields)) ≤ ENNReal.ofReal (2*z.η) ∧
    sliceNorm I.toFields t 4 (temporalArray I.toFields) +
      sliceNorm I.toFields t 2 (I.d (temporalArray I.toFields)) ≤ ENNReal.ofReal (2*z.η) := by
  have h₂ : ENNReal.ofReal (2:ℝ) = 2 := by norm_num
  have h₄ : ENNReal.ofReal (4:ℝ) = 4 := by norm_num
  have hs : √2 ≤ (2:ℝ) := Real.sqrt_le_iff.mpr ⟨zero_le_two,by norm_num⟩
  have hm : ENNReal.ofReal √2 * ENNReal.ofReal z.m ≤ ENNReal.ofReal (2*z.η) := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul hs z.m_le z.m_mem.1.le zero_le_two)
  have hd {ι : Type} {U : ι → ChartPoint → ℝ} (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab S))
      (i : Fin 3 × ι) : ContDiffOn ℝ ∞ (I.d U i) (slab S) :=
    ((hU i.2).fderivWithin I.unique (by simp)).clm_apply (I.e_smooth i.1.succ)
  have a₁ := sliceNorm_le (B := I.toFramed) I.pairs_smooth (fun _ hz => spatialArray_len hz)
    one_le_two ht
  have a₂ := sliceNorm_le (B := I.toFramed) (hd I.pairs_smooth)
    (fun _ hz => d_spatialArray_len hz) one_le_two ht
  have a₃ := sliceNorm_le (B := I.toFramed) I.pairs₀_smooth (fun _ hz => temporalArray_len hz)
    (p := 4) (by norm_num) ht
  have a₄ := sliceNorm_le (B := I.toFramed) (hd I.pairs₀_smooth)
    (fun _ hz => d_temporalArray_len hz) one_le_two ht
  rw [h₂] at a₁ a₂ a₄
  rw [h₄] at a₃
  refine ⟨(add_le_add a₁ a₂).trans ?_,(add_le_add a₃ a₄).trans ?_⟩
  · rw [← mul_add]
    exact (mul_le_mul_right I.normalData.spatial _).trans hm
  · rw [← mul_add]
    exact (mul_le_mul_right I.normalData.temporal _).trans hm

end Curvature.Strategy.Provisional
