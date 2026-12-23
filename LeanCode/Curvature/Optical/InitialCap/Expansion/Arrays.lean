import Curvature.Optical.Bootstrap.Fourier
import Curvature.Optical.InitialCap.Norms
import Curvature.Optical.InitialCap.Expansion.Square
import Curvature.Optical.Massive.Arrays.Time.Commute
import Curvature.Sharp.BesovEmbedding

/-!
# Fourier norms of arrays

For Lemma `st:fd096-3:expansion`. The Fourier norms of an array are controlled by the sizes of its
entries. A product of two functions of order one half has a summable dyadic decomposition.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.InitialCap

open Sharp (X Cutoff)
open Sharp.Euclidean (realSize realSize_physical)
open Sharp.ProductEnvelope (RealH cost cost_pos)
open Sharp.Frame (ListSpace Word)
open Sobolev (Hs L2Class)
open Sobolev.VectorDistribution (real_agreement realInjection L1Loc)
open CutTrace (Weak Positive listSize size)
open Planar.Bands (fixedRealFourier)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

variable {κ : Type*} [Fintype κ]

/-- The array with the given entries. -/
def array (t : κ → X → ℝ) (y : X) : EuclideanSpace ℝ κ := WithLp.toLp 2 fun k => t k y

/-- The Fourier norm of an array is the root sum of squares of its entries. -/
theorem array_size {a : ℝ} (ha : 0 ≤ a) {t : κ → X → ℝ} (hc : ∀ k, Continuous (t k))
    (h : ∀ k, size a (t k) < ⊤) : fourierSize a (array t) = listSize a t := by
  obtain ⟨hf,u,hu,hn⟩ := CutTrace.realizes_list hc h
  have he : array t =ᵐ[volume] Hs.realPhysical ha u :=
    (L1Loc.repr_ofFunction ℝ hf).symm.trans ((real_agreement ha _ u).mp hu.symm)
  have hm : MemLp (array t) 2 volume := (Lp.memLp _).ae_eq he.symm
  have hl : hm.toLp (array t) = Hs.realPhysical ha u := Lp.ext (hm.coeFn_toLp.trans he)
  rw [fourierSize,dif_pos hm,hl,realSize_physical,hn]

/-- Order one half controls every smaller order of an array. -/
theorem array_weak {a : ℝ} (ha : 0 ≤ a) (hh : a ≤ 1/2) {t : κ → X → ℝ} {B : κ → ℝ}
    (h : ∀ k, Weak (1/2) (t k) (B k)) :
    fourierSize a (array t) ≤ ENNReal.ofReal (∑ k, B k) := by
  have hl (k) := (h k).lower hh
  rw [array_size ha (fun k => (h k).continuous)
    (fun k => (hl k).size_le.trans_lt ENNReal.ofReal_lt_top),
    ENNReal.ofReal_sum_of_nonneg fun k _ => (h k).nonneg]
  exact (listSize_le _ _).trans (Finset.sum_le_sum fun k _ => (hl k).size_le)

/-- Lebesgue norms of an array from those of its entries. -/
theorem entries_lp {f : X → EuclideanSpace ℝ κ} {B : κ → ℝ} (hB : ∀ k, 0 ≤ B k)
    (hc : ∀ k, Continuous fun y => f y k) {r : ℝ≥0∞} (hr : 1 ≤ r)
    (h : ∀ k, eLpNorm (fun y => f y k) r volume ≤ ENNReal.ofReal (B k)) :
    eLpNorm f r volume ≤ ENNReal.ofReal (∑ k, B k) := by
  have hn (y : X) : ‖f y‖ ≤ (∑ k, fun y => ‖f y k‖) y := by
    rw [Finset.sum_apply,EuclideanSpace.norm_eq,Real.sqrt_le_iff]
    exact ⟨Finset.sum_nonneg fun k _ => norm_nonneg (f y k),
      Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => norm_nonneg (f y k)⟩
  have hm (k : κ) : AEStronglyMeasurable (fun y => ‖f y k‖) volume :=
    (hc k).norm.aestronglyMeasurable
  have hs := eLpNorm_sum_le (s := Finset.univ) (f := fun k y => ‖f y k‖) (fun k _ => hm k) hr
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hB k]
  refine (eLpNorm_mono_real hn).trans (hs.trans (Finset.sum_le_sum fun k _ => ?_))
  exact (eLpNorm_norm fun y => f y k).trans_le (h k)

/-- Uniform Lebesgue bounds of arrays with entries of order one half. -/
theorem entries_half {ι : Type*} {η : ι → ℝ} (hη : ∀ i, 0 ≤ η i)
    {t : ι → X → EuclideanSpace ℝ κ} (h : ∀ k, Half η fun i y => t i y k) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ i, eLpNorm (t i) 2 volume ≤ ENNReal.ofReal (S * η i) ∧
      eLpNorm (t i) 4 volume ≤ ENNReal.ofReal (S * η i) := by
  choose B hB hb using fun k => (h k).scalar_lp
  refine ⟨∑ k, B k,Finset.sum_nonneg fun k _ => hB k,fun i => ?_⟩
  rw [Finset.sum_mul]
  exact ⟨entries_lp (fun k => mul_nonneg (hB k) (hη i)) (fun k => ((h k).smooth i).continuous)
      (by norm_num) fun k => (hb k i).1,
    entries_lp (fun k => mul_nonneg (hB k) (hη i)) (fun k => ((h k).smooth i).continuous)
      (by norm_num) fun k => (hb k i).2⟩

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (C : Cutoff)

theorem size_mem {a : ℝ} {f : X → E} (h : fourierSize a f < ⊤) : MemLp f 2 volume := by
  by_contra hn
  rw [fourierSize,dif_neg hn] at h
  exact lt_irrefl _ h

/-- The blocks of an array of order one half are summable. -/
theorem blocks_half {f : X → E} (h : MemLp f 2 volume) : fourierBlocks C f ≤
    ENNReal.ofReal (Massive.Arrays.bulkCost (1/2)) * fourierSize (1/2) f := by
  rw [fourierBlocks,dif_pos h,fourierSize,dif_pos h]
  exact Bootstrap.Blocks.fixed C le_rfl

theorem blocks_map {f : X → E} (h : MemLp f 2 volume) (T : E →L[ℝ] F) :
    fourierBlocks C (fun y => T (f y)) ≤ ENNReal.ofReal ‖T‖ * fourierBlocks C f := by
  have hm : MemLp (fun y => T (f y)) 2 volume := T.comp_memLp' h
  have he : hm.toLp _ = T.compLpL 2 volume (h.toLp f) := Lp.ext (by
    filter_upwards [hm.coeFn_toLp,T.coeFn_compLpL (h.toLp f),h.coeFn_toLp] with y h₁ h₂ h₃
    rw [h₁,h₂,h₃])
  rw [fourierBlocks,dif_pos hm,fourierBlocks,dif_pos h,he,fixedRealFourier,fixedRealFourier,
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (Massive.Arrays.project_map_norm C T j _)

theorem blocks_add {f g : X → E} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    fourierBlocks C (fun y => f y + g y) ≤ fourierBlocks C f + fourierBlocks C g := by
  have hm : MemLp (fun y => f y + g y) 2 volume := hf.add hg
  have he : hm.toLp _ = hf.toLp f + hg.toLp g := MemLp.toLp_add hf hg
  rw [fourierBlocks,dif_pos hm,fourierBlocks,dif_pos hf,fourierBlocks,dif_pos hg,he,
    fixedRealFourier,fixedRealFourier,fixedRealFourier,← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [map_add]
  exact enorm_add_le _ _

/-- The product of two functions of order one half. -/
theorem blocks_mul {f g : X → ℝ} {A B : ℝ} (hf : Positive (1/2) f A) (hg : Positive (1/2) g B) :
    MemLp (fun y => f y * g y) 2 volume ∧
      fourierBlocks C (fun y => f y * g y) ≤ ENNReal.ofReal (cost * A * B) := by
  obtain ⟨h₀,u,hu,he⟩ := hf
  obtain ⟨_,v,hv,he'⟩ := hg
  obtain ⟨z,hz,hb⟩ := Sharp.BesovEmbedding.real_product C u v
  have hp : (fun y => f y * g y) =ᵐ[volume] z := by
    filter_upwards [he,he',hz] with y h₁ h₂ h₃
    rw [h₃,← h₁,← h₂]
  have hm : MemLp (fun y => f y * g y) 2 volume := (Lp.memLp z).ae_eq hp.symm
  refine ⟨hm,?_⟩
  have hl : hm.toLp _ = z := Lp.ext (hm.coeFn_toLp.trans hp)
  rw [fourierBlocks,dif_pos hm,hl,Planar.Bands.fixedRealFourier_eq]
  refine hb.trans ?_
  have hA := (norm_nonneg u).trans hu
  have hB := (norm_nonneg v).trans hv
  have hc : 0 ≤ cost := cost_pos.le
  rw [ENNReal.ofReal_mul (mul_nonneg hc hA),ENNReal.ofReal_mul hc,← ofReal_norm,← ofReal_norm]
  gcongr

end Curvature.Optical.InitialCap
