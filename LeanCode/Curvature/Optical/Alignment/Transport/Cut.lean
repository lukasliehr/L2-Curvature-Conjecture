import Curvature.Optical.Alignment.SlabEnergy
import Curvature.Optical.Bootstrap.Fourier

/-!
# Fourier blocks of a list restricted to a set of times

For Lemma `st:a16-alignment:transport`. The indicator of a set of times commutes with every spatial
block. On a set of times of length `r` the block norm in `L²_t` is at most `√r` times the one in
`L^∞_t`. A list which is smooth up to both caps with fixed compact support has finite block norms.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Alignment.PlanarTransport

open Fourier.ProductL2 (slice slice_eq slice_zero slice_of_ae coe_slice)
open Planar.Bands (realFourier fixedRealFourier measurable_realFourier)
open Sharp (Cutoff X slab time realProject)
open Sobolev (Gradient classicalGradient)

variable {E : Type*} [NormedAddCommGroup E] {S : ℝ} {J J' : Set ℝ} {u : ℝ × X → E}

/-- The list on the times in `J`, continued by zero. -/
def cut (J : Set ℝ) (u : ℝ × X → E) : ℝ × X → E := (Prod.fst ⁻¹' J).indicator u

theorem cut_mem {z : ℝ × X} (hz : z.1 ∈ J) : cut J u z = u z :=
  indicator_of_mem (show z ∈ Prod.fst ⁻¹' J from hz) u

theorem cut_notMem {z : ℝ × X} (hz : z.1 ∉ J) : cut J u z = 0 :=
  indicator_of_notMem (show z ∉ Prod.fst ⁻¹' J from hz) u

theorem cut_memLp (hJ : MeasurableSet J) (hu : MemLp u 2 (slab S)) : MemLp (cut J u) 2 (slab S) :=
  hu.indicator (measurable_fst hJ)

theorem slice_cut (t : ℝ) : slice volume (cut J u) t = J.indicator (slice volume u) t := by
  by_cases ht : t ∈ J
  · have he : (fun y => cut J u (t,y)) = fun y => u (t,y) := funext fun y => cut_mem ht
    rw [indicator_of_mem ht]
    by_cases hm : MemLp (fun y => u (t,y)) 2 volume
    · exact slice_of_ae (he ▸ (coe_slice hm).symm)
    · rw [slice_zero hm,slice_zero (he ▸ hm)]
  · rw [indicator_of_notMem ht]
    refine slice_of_ae ?_
    filter_upwards [Lp.coeFn_zero E 2 (volume : Measure X)] with y hy
    rw [hy,cut_notMem ht]
    rfl

section Blocks
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C : Cutoff) {q : ℝ≥0∞}

theorem project_cut (j : ℕ) : (fun t => realProject C j (slice volume (cut J u) t)) =
    J.indicator fun t => realProject C j (slice volume u t) := by
  funext t
  rw [slice_cut]
  by_cases ht : t ∈ J
  · rw [indicator_of_mem ht,indicator_of_mem ht]
  · rw [indicator_of_notMem ht,indicator_of_notMem ht,map_zero]

theorem blocks_cut : realFourier C q S (cut J u) =
    ∑' j, eLpNorm (J.indicator fun t => realProject C j (slice volume u t)) q (time S) :=
  tsum_congr fun j => by rw [project_cut]

theorem blocks_cut_mono (h : J ⊆ J') :
    realFourier C q S (cut J u) ≤ realFourier C q S (cut J' u) := by
  rw [blocks_cut,blocks_cut]
  exact ENNReal.tsum_le_tsum fun j => eLpNorm_mono fun t => norm_indicator_le_of_subset h _ t

theorem blocks_cut_le : realFourier C q S (cut J u) ≤ realFourier C q S u := by
  rw [blocks_cut]
  exact ENNReal.tsum_le_tsum fun j => eLpNorm_mono fun t => norm_indicator_le_norm_self _ t

theorem blocks_cut_full : realFourier C q S (cut (Icc 0 S) u) = realFourier C q S u := by
  rw [blocks_cut]
  refine tsum_congr fun j => eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using indicator_of_mem ht _

theorem blocks_cut_null (hJ : MeasurableSet J) (h : volume J = 0) :
    realFourier C q S (cut J u) = 0 := by
  rw [blocks_cut]
  refine ENNReal.tsum_eq_zero.mpr fun j => ?_
  have h₀ : (time S).restrict J = 0 := by
    rw [Measure.restrict_eq_zero]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self h
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hJ,h₀,eLpNorm_measure_zero]

/-- Cauchy--Schwarz in time on each block. -/
theorem blocks_cut_two (hJ : MeasurableSet J) :
    realFourier C 2 S (cut J u) ≤ volume J ^ (1/2:ℝ) * realFourier C ⊤ S (cut J u) := by
  rw [blocks_cut,blocks_cut,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hJ,eLpNorm_indicator_eq_eLpNorm_restrict hJ,
    eLpNorm_exponent_top]
  refine (eLpNorm_le_of_ae_enorm_bound (enorm_ae_le_eLpNormEssSup _ _)).trans ?_
  rw [smul_eq_mul,Measure.restrict_apply_univ,mul_comm]
  refine mul_le_mul' ?_ le_rfl
  rw [show (2:ℝ≥0∞).toReal⁻¹ = (1/2:ℝ) by norm_num]
  exact ENNReal.rpow_le_rpow (Measure.restrict_le_self J) (by norm_num)

theorem blocks_cut_split (hu : AEStronglyMeasurable u (slab S)) (hJ : MeasurableSet J)
    (hJ' : MeasurableSet J') (h : J ⊆ J') : realFourier C 2 S (cut J' u) ≤
      realFourier C 2 S (cut J u) + realFourier C 2 S (cut (J' \ J) u) := by
  rw [blocks_cut,blocks_cut,blocks_cut,← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun j => ?_
  have hm := measurable_realFourier C hu j
  refine le_trans (le_of_eq ?_) (eLpNorm_add_le (hm.indicator hJ) (hm.indicator (hJ'.diff hJ))
    (by norm_num))
  refine congrArg (fun f => eLpNorm f 2 (time S)) ?_
  conv_lhs => rw [← union_sdiff_cancel h]
  exact indicator_union_of_disjoint disjoint_sdiff_right _

end Blocks

/-! ### Smooth lists of compact support -/

set_option quotPrecheck false in
local notation "𝓧" => Icc (0:ℝ) S ×ˢ (univ : Set X)

theorem slice_bound {F : Type*} [NormedAddCommGroup F] {f : X → F} {O : Set X} {M : ℝ}
    (h₀ : ∀ y ∉ O, f y = 0) (h : ∀ y ∈ O, ‖f y‖ ≤ M) :
    eLpNorm f 2 volume ≤ ‖M‖ₑ * volume O ^ (1/(2:ℝ≥0∞).toReal) := by
  refine (eLpNorm_mono (g := O.indicator fun _ => M) fun y => ?_).trans
    (eLpNorm_indicator_const_le M 2)
  by_cases hy : y ∈ O
  · rw [indicator_of_mem hy]
    exact (h y hy).trans (le_abs_self M)
  · rw [indicator_of_notMem hy,h₀ y hy,norm_zero,norm_zero]

variable [InnerProductSpace ℝ E] {O : Set X}

theorem slabGradient_outside (hO : IsCompact O) (h₀ : ∀ z : ℝ × X, z.2 ∉ O → u z = 0) {z : ℝ × X}
    (hz : z.2 ∉ O) : slabGradient u z = 0 := by
  have he : (fun y => u (z.1,y)) =ᶠ[𝓝 z.2] fun _ => 0 := by
    filter_upwards [hO.isClosed.isOpen_compl.mem_nhds hz] with y hy using h₀ (z.1,y) hy
  refine PiLp.ext fun i => ?_
  change fderiv ℝ (fun y => u (z.1,y)) z.2 (Sobolev.axis i) = 0
  rw [he.fderiv_eq,fderiv_const_apply]
  rfl

/-- A smooth list of compact support has bounded slices in `L²` with bounded gradients. -/
theorem slices_bounded (hS : 0 < S) (hu : ContDiffOn ℝ ∞ u 𝓧) (hO : IsCompact O)
    (h₀ : ∀ z : ℝ × X, z.2 ∉ O → u z = 0) : ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ t ∈ Icc 0 S,
      eLpNorm (fun y => u (t,y)) 2 volume ≤ M ∧
      eLpNorm (classicalGradient fun y => u (t,y)) 2 volume ≤ M := by
  have hk : IsCompact (Icc (0:ℝ) S ×ˢ O) := isCompact_Icc.prod hO
  have hs : Icc (0:ℝ) S ×ˢ O ⊆ 𝓧 := prod_mono_right (subset_univ O)
  obtain ⟨a,ha⟩ := hk.exists_bound_of_continuousOn (hu.continuousOn.mono hs)
  obtain ⟨b,hb⟩ := hk.exists_bound_of_continuousOn ((slabGradient_continuous hS hu).mono hs)
  have hv : volume O ^ (1/(2:ℝ≥0∞).toReal) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) hO.measure_lt_top.ne
  refine ⟨max (‖a‖ₑ * volume O ^ (1/(2:ℝ≥0∞).toReal)) (‖b‖ₑ * volume O ^ (1/(2:ℝ≥0∞).toReal)),
    max_lt (ENNReal.mul_lt_top enorm_lt_top hv) (ENNReal.mul_lt_top enorm_lt_top hv),
    fun t ht => ⟨?_,?_⟩⟩
  · exact (slice_bound (fun y hy => h₀ (t,y) hy) fun y hy => ha (t,y) ⟨ht,hy⟩).trans
      (le_max_left _ _)
  · exact (slice_bound (fun y hy => slabGradient_outside hO h₀ (z := (t,y)) hy)
      fun y hy => hb (t,y) ⟨ht,hy⟩).trans (le_max_right _ _)

theorem slice_memLp (hS : 0 < S) (hu : ContDiffOn ℝ ∞ u 𝓧) (hO : IsCompact O)
    (h₀ : ∀ z : ℝ × X, z.2 ∉ O → u z = 0) {t : ℝ} (ht : t ∈ Icc 0 S) :
    MemLp (fun y => u (t,y)) 2 volume := by
  obtain ⟨M,hM,hb⟩ := slices_bounded hS hu hO h₀
  exact ⟨(slice_smooth hu ht).continuous.aestronglyMeasurable,(hb t ht).1.trans_lt hM⟩

variable [FiniteDimensional ℝ E]

theorem slab_memLp (hS : S ∈ Ioc 0 1) (hu : ContDiffOn ℝ ∞ u 𝓧) (hO : IsCompact O)
    (h₀ : ∀ z : ℝ × X, z.2 ∉ O → u z = 0) : MemLp u 2 (slab S) := by
  obtain ⟨M,hM,hb⟩ := slices_bounded hS.1 hu hO h₀
  have hm := strip_measurable hu.continuousOn
  exact ⟨hm,(slab_two_le hm hS.2 fun t ht => (hb t ht).1).trans_lt hM⟩

/-- The block norm of a smooth list with compact support is finite before any estimate. -/
theorem blocks_finite (C : Cutoff) (hS : 0 < S) (hu : ContDiffOn ℝ ∞ u 𝓧) (hO : IsCompact O)
    (h₀ : ∀ z : ℝ × X, z.2 ∉ O → u z = 0) : realFourier C ⊤ S u < ⊤ := by
  obtain ⟨M,hM,hb⟩ := slices_bounded hS hu hO h₀
  refine (Bootstrap.Blocks.uniform C (A := M+M) ?_).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hM,hM⟩))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hs := slice_smooth hu ht
  have m₀ := slice_memLp hS hu hO h₀ ht
  have m₁ : MemLp (classicalGradient fun y => u (t,y)) 2 volume :=
    ⟨(Sobolev.classicalGradient_continuous (hs.of_le (by simp))).aestronglyMeasurable,
      (hb t ht).2.trans_lt hM⟩
  rw [slice_eq m₀]
  exact (half_classical (hs.of_le (by simp)) m₀ m₁).trans (add_le_add (hb t ht).1 (hb t ht).2)

end Curvature.Optical.Alignment.PlanarTransport
