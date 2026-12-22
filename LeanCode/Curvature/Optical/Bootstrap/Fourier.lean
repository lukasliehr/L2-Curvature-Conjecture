import Curvature.Optical.Planar.Bands.Fourier
import Curvature.Optical.Massive.Arrays.Time.Bulk
import Curvature.Sharp.SquareSum
import Curvature.Measure.LengthTriangle
import Curvature.Optical.Hodge.Analysis.Time

/-!
# Fourier blocks on a slab or a single slice

For `st:fd115-3:blocks`, reconstruction bounds the mixed norm
directly by the sum of the time norms, including an infinite sum.
On a singleton the essential time supremum is replaced by the
prescribed spatial norm. Positivity of the interval length enters
only in passing from essential bounds to values at a specified time.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Blocks

open Sharp (X Cutoff time slab realProject scale)
open Sharp.Euclidean (realSize)
open Sobolev (L2Class embedL2)
open Planar.Bands (realFourier fixedRealFourier measurable_slice measurable_realFourier)
open Fourier.ProductL2 (slice slice_zero stronglyMeasurable_slice)
open Massive.Arrays (bulkCost)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {s t : ℝ} (C : Cutoff) {u : ℝ × X → E} {A : ℝ≥0∞}

/-- The zero convention on a bad slice is uniform in the block index. -/
theorem inadmissible {t : ℝ} (h : ¬ MemLp (fun x => u (t,x)) 2 volume) (j : ℕ) :
    slice volume u t = 0 ∧ realProject C j (slice volume u t) = 0 :=
  ⟨slice_zero h,by rw [slice_zero h,map_zero]⟩

theorem measurable (hu : StronglyMeasurable u) :
    StronglyMeasurable (slice volume u) ∧
    ∀ j, StronglyMeasurable (fun t => realProject C j (slice volume u t)) := by
  letI : SeparableSpace (Lp ℝ 2 (volume : Measure X)) :=
    (Fourier.separable_euclidean_L2 2 ℝ).1
  have he := stronglyMeasurable_slice volume hu
  exact ⟨he,fun j => (realProject C j).continuous.comp_stronglyMeasurable he⟩

theorem mixed {q : ℝ≥0∞} (hq : 1 ≤ q) (hu : AEStronglyMeasurable u (slab s)) :
    eLpNorm (slice volume u) q (time s) ≤ realFourier C q s u := by
  have hm := measurable_realFourier C hu
  have hr (t : ℝ) := Sharp.realProject_hasSum C (slice volume u t)
  exact (eLpNorm_congr_ae (.of_forall fun t => (hr t).tsum_eq.symm)).trans_le
    (eLpNorm_tsum_le_tsum hq hm (.of_forall fun t => (hr t).summable))

theorem both (hu : AEStronglyMeasurable u (slab s)) :
    eLpNorm (slice volume u) 2 (time s) ≤ realFourier C 2 s u ∧
    eLpNorm (slice volume u) ⊤ (time s) ≤ realFourier C ⊤ s u :=
  ⟨mixed C (by norm_num) hu,mixed C le_top hu⟩

def ratio := (2:ℝ)^(-(1/2:ℝ))
def weight (j : ℕ) := (14:ℝ)^(1/2:ℝ) * ratio^j

theorem series :
    ∑' j, ENNReal.ofReal (weight j) = ENNReal.ofReal (bulkCost (1/2)) := by
  have ht : ratio < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hp : 0 ≤ ratio := by unfold ratio; positivity
  have hg := (hasSum_geometric_of_lt_one hp ht).mul_left ((14:ℝ)^(1/2:ℝ))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by unfold weight; positivity)
    (show Summable weight from hg.summable)]
  exact congrArg ENNReal.ofReal hg.tsum_eq

theorem decay (j : ℕ) (v : L2Class 2 E) :
    ‖realProject C j v‖ₑ ≤ ENNReal.ofReal (weight j) * realSize (1/2) v := by
  have h := Sharp.project_estimate C (1/2) j (embedL2 v)
  have he : ‖Sharp.project C j (embedL2 v)‖ₑ = ‖realProject C j v‖ₑ := by
    rw [← Sharp.embed_realProject,← ofReal_norm,← ofReal_norm,Sobolev.norm_embedL2]
  rw [he,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at h
  have hi : ratio^j * scale j ^ (1/2:ℝ) = 1 := by
    rw [ratio,scale,← Real.rpow_natCast_mul (by norm_num),← Real.rpow_mul_natCast (by norm_num),
      ← Real.rpow_add (by norm_num)]
    ring_nf
    exact Real.rpow_zero _
  have ht := mul_le_mul_right h (ENNReal.ofReal (ratio^j))
  have hp : 0 ≤ ratio := by unfold ratio; positivity
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),hi,ENNReal.ofReal_one,one_mul,
    ← mul_assoc,← ENNReal.ofReal_mul (by positivity),mul_comm (ratio^j)] at ht
  exact ht

theorem fixed {v : L2Class 2 E} (hv : realSize (1/2) v ≤ A) :
    fixedRealFourier C v ≤ ENNReal.ofReal (bulkCost (1/2)) * A := by
  rw [← series,← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum fun j => (decay C j v).trans (mul_le_mul_right hv _)

theorem uniform (hu : ∀ᵐ t ∂time s, realSize (1/2) (slice volume u t) ≤ A) :
    realFourier C ⊤ s u ≤ ENNReal.ofReal (bulkCost (1/2)) * A := by
  rw [← series,← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_enorm_bound
    (hu.mono fun t ht => (decay C j _).trans (mul_le_mul_right ht _))

theorem singleton (v : L2Class 2 E) (hv : realSize (1/2) v ≤ A) :
    realFourier C 2 0 u = 0 ∧
    fixedRealFourier C v ≤ ENNReal.ofReal (bulkCost (1/2)) * A := by
  refine ⟨?_,fixed C hv⟩
  simp [realFourier,time]

theorem at_time (hs : 0 < s) {v : ℝ → L2Class 2 E}
    (hc : ContinuousOn v (Icc 0 s)) (he : v =ᵐ[time s] slice volume u) (ht : t ∈ Icc 0 s)
    (j : ℕ) : ‖realProject C j (v t)‖ₑ ≤
      eLpNorm (fun a => realProject C j (slice volume u a)) ⊤ (time s) := by
  have he' : (fun a => realProject C j (v a)) =ᵐ[time s] fun a => realProject C j (slice volume u a) := he.fun_comp _
  rw [← eLpNorm_congr_ae he',eLpNorm_exponent_top]
  let f := fun a => ‖realProject C j (v a)‖ₑ
  have hf : ContinuousOn f (Icc 0 s) :=
    ((realProject C j).continuous.comp_continuousOn hc).enorm
  have ha : f =ᵐ[time s] fun a => min (f a) (essSup f (time s)) :=
    (ENNReal.ae_le_essSup f).mono fun _ h => (min_eq_left h).symm
  have hh := Measure.eqOn_Icc_of_ae_eq volume hs.ne ha hf (hf.inf continuousOn_const)
  exact min_eq_left_iff.mp (hh ht).symm

end Curvature.Optical.Bootstrap.Blocks
