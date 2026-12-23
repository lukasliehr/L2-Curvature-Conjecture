import Curvature.Optical.Alignment.ScreenEnergy
import Curvature.Optical.Alignment.Transport.Cut
import Curvature.Sharp.FrameComparison.Weights

/-!
# Cut lists on a leaf and their block sums

For Lemmas `st:fd115-3:shear` and `st:fd115-3:gradients`. The translated cutoffs are multipliers of
the half-order space of the plane. The heat block norm of a leaf is bounded by the Fourier block sum
of the component list, and a list which is smooth up to the caps with compact support in the labels
is continuous in `L²`, so that each of its slices is controlled by the uniform block sum.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Alignment

open Fourier.ProductL2 (coe_slice slice slice_of_ae)
open Heat (Profiles)
open Planar.Bands (comparisonCost fixedHeat fixedRealFourier realFourier)
open Sharp (Cutoff slab time)
open Sharp.Euclidean (realSize)
open Sharp.Frame (Leaf ListSpace frameFactor)
open Sobolev (L2Class)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K S : ℝ} {p q : ℕ}

/-! ### The cutoffs on the half-order space -/

/-- The cost of a cutoff with values in `[-1,1]`, derivative at most G and support of area at most
G on the half-order space. -/
def cutCost (G : ℝ) : ℝ := Sharp.Fractional.cost (1/2) * ((1+G) + (1+G)^3)

theorem cutCost_pos {G : ℝ} (hG : 0 ≤ G) : 0 < cutCost G :=
  mul_pos (Sharp.Fractional.cost_pos (by constructor <;> norm_num)) (by positivity)

theorem cut_half (C : Cutoff) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {ϑ : R₂ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) {G : ℝ} (hG : 0 ≤ G)
    (h₁ : ∀ y, |ϑ y| ≤ 1) (h₂ : ∀ y, ‖fderiv ℝ ϑ y‖ ≤ G)
    (h₃ : volume (tsupport ϑ) ≤ ENNReal.ofReal G) {u v : L2Class 2 V}
    (he : ⇑v =ᵐ[volume] fun y => ϑ y • u y) :
    realSize (1/2) v ≤ ENNReal.ofReal (cutCost G) * realSize (1/2) u := by
  have hs : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hn (y : R₂) : ‖Sharp.Frame.gradient ϑ y‖ = ‖fderiv ℝ ϑ y‖ := by
    have he : fderiv ℝ ϑ y = innerSL ℝ (Sharp.Frame.gradient ϑ y) := by
      refine ContinuousLinearMap.ext fun x => ?_
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr x]
      rw [map_sum,innerSL_apply_apply,PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply]
      rfl
    rw [he,innerSL_apply_norm]
  have hz : Function.support (Sharp.Frame.gradient ϑ) ⊆ tsupport ϑ := fun y hy => by
    by_contra h
    refine hy (norm_eq_zero.mp ((hn y).trans (norm_eq_zero.mpr ?_)))
    exact Function.notMem_support.mp fun hy => h (support_fderiv_subset ℝ hy)
  have hg : eLpNorm (Sharp.Frame.gradient ϑ) 2 volume ≤ ENNReal.ofReal ((1+G)^3) := by
    rw [← eLpNorm_restrict_eq_of_support_subset hz]
    refine (eLpNorm_le_of_ae_bound (.of_forall fun y => (hn y).trans_le (h₂ y))).trans ?_
    rw [Measure.restrict_apply_univ,ENNReal.toReal_ofNat]
    have h : volume (tsupport ϑ) ^ ((2:ℝ)⁻¹) ≤ ENNReal.ofReal (1+G) := by
      refine (ENNReal.rpow_le_rpow (h₃.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left
        zero_le_one))) (by norm_num)).trans ?_
      have h₁ : 1 ≤ ENNReal.ofReal (1+G) :=
        ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_right hG)
      exact (ENNReal.rpow_le_rpow_of_exponent_le h₁ (by norm_num)).trans_eq (ENNReal.rpow_one _)
    refine (mul_le_mul_left h _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_nonneg hG hG,mul_nonneg hG (mul_nonneg hG hG)]
  exact Sharp.Frame.real_multiplier (Sharp.Fractional.cost_pos hs)
    (Sharp.Frame.scalarBound C hs) (by positivity) hϑ (fun y => (h₁ y).trans
      (le_add_of_nonneg_right hG)) hg he

/-! ### The heat block norm of a leaf -/

/-- The norm in `B⁰_{2,1}` of a leaf for the heat blocks. It is infinite outside the leaf `L²`. -/
def leafBesov (P : Profiles) (L : Leaf K) (F : R₂ → Tensor R₂ p q) : ℝ≥0∞ :=
  open scoped Classical in
  if h : MemLp (L.list F) 2 L.P.μ then fixedHeat P L (h.toLp (L.list F)) else ⊤

theorem read_list (L : Leaf K) {F : R₂ → Tensor R₂ p q} (hm : MemLp (L.list F) 2 L.P.μ)
    (h : MemLp (L.list F) 2 volume) :
    L.read (p+q) (hm.toLp (L.list F)) = h.toLp (L.list F) := by
  refine Lp.ext ((L.read_ae (p+q) (hm.toLp (L.list F))).trans ?_)
  exact (L.P.volume_ac.ae_eq hm.coeFn_toLp).trans h.coeFn_toLp.symm

theorem leafBesov_le (C : Cutoff) (P : Profiles) (L : Leaf K) (hL : L.density)
    {F : R₂ → Tensor R₂ p q} (h : MemLp (L.list F) 2 volume) : leafBesov P L F ≤
      ENNReal.ofReal (comparisonCost K (p+q) P) * fixedRealFourier C (h.toLp (L.list F)) := by
  have hm : MemLp (L.list F) 2 L.P.μ := ⟨h.1.mono_ac (withDensity_absolutelyContinuous _ _),
    (Sharp.Frame.leaf_two L.P (L.list F)).1.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2)⟩
  have h₁ := (Planar.Besov.fixed P C L hL (hm.toLp (L.list F))).1
  rw [read_list L hm h] at h₁
  rw [leafBesov,dif_pos hm]
  have hc : 0 < comparisonCost K (p+q) P := mul_pos (Real.sqrt_pos.mpr L.P.pos)
    (zero_lt_one.trans_le (Sharp.HeatComparison.one_le_cost K (p+q) P))
  exact (ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp h₁

/-- The block sum of a cut list on a leaf by the half-order size of the field. -/
theorem cut_leaf (C : Cutoff) (L : Leaf K) {F : R₂ → Tensor R₂ p q}
    (hF : Planar.fractional L (1/2) F < ⊤) {ϑ : R₂ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) {G : ℝ}
    (hG : 0 ≤ G) (h₁ : ∀ y, |ϑ y| ≤ 1) (h₂ : ∀ y, ‖fderiv ℝ ϑ y‖ ≤ G)
    (h₃ : volume (tsupport ϑ) ≤ ENNReal.ofReal G) :
    ∃ h : MemLp (L.list fun y => ϑ y • F y) 2 volume,
      fixedRealFourier C (h.toLp (L.list fun y => ϑ y • F y)) ≤ ENNReal.ofReal
        (Massive.Arrays.bulkCost (1/2) * (cutCost G * frameFactor K (p+q) (1/2))) *
          Planar.fractional L (1/2) F := by
  have hs : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have he : (L.list fun y => ϑ y • F y) = fun y => ϑ y • L.list F y :=
    funext fun y => map_smul (Sharp.Frame.components (L.e y) p q) _ _
  have hm := (ScreenEnergy.leaf_mem L hF).2
  have h : MemLp (L.list fun y => ϑ y • F y) 2 volume := by
    rw [he]
    refine hm.of_le (hϑ.continuous.aestronglyMeasurable.smul hm.1) (.of_forall fun y => ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (h₁ y)
  have hb := cut_half C hϑ hG h₁ h₂ h₃ (u := hm.toLp (L.list F))
    (v := h.toLp (L.list fun y => ϑ y • F y)) (by
      filter_upwards [h.coeFn_toLp,hm.coeFn_toLp] with y hy hy'
      rw [hy,hy',he])
  have hc := cutCost_pos hG
  have hf := Sharp.Frame.frameFactor_pos L.P.pos (p+q) hs
  have hk := Massive.Arrays.one_le_bulkCost hs.1
  refine ⟨h,(Bootstrap.Blocks.fixed C (hb.trans (mul_le_mul_right
    (ScreenEnergy.half_list_le L hF hm) _))).trans_eq ?_⟩
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hc.le]
  ring

/-! ### Slices of compactly supported lists -/

section Slices
variable {E : Type*} [NormedAddCommGroup E] {u : ℝ × R₂ → E} {O : Set R₂}

set_option quotPrecheck false in
local notation "𝓧" => Icc (0:ℝ) S ×ˢ (univ : Set R₂)

/-- A continuous list with a fixed compact support in the labels is continuous in `L²`. -/
theorem compact_slices (hu : ContinuousOn u 𝓧) (hO : IsCompact O)
    (h₀ : ∀ z : ℝ × R₂, z.2 ∉ O → u z = 0) (h : ∀ t ∈ Icc 0 S, MemLp (fun y => u (t,y)) 2 volume) :
    ContinuousOn (slice volume u) (Icc 0 S) := by
  have hc : UniformContinuousOn u (Icc 0 S ×ˢ O) :=
    (isCompact_Icc.prod hO).uniformContinuousOn_of_continuous
      (hu.mono (prod_mono_right (subset_univ O)))
  intro t ht
  rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  have hV : volume O ≠ ⊤ := hO.measure_lt_top.ne
  let k : ℝ := (volume O ^ (1/2:ℝ)).toReal + 1
  have hk : 0 < k := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hb⟩ := Metric.uniformContinuousOn_iff.mp hc (ε/k) (div_pos hε hk)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)]
    with r hr hd
  have hp (y : R₂) : ‖u (r,y) - u (t,y)‖ ≤ ε/k := by
    by_cases hy : y ∈ O
    · rw [← dist_eq_norm]
      refine (hb (r,y) ⟨hr,hy⟩ (t,y) ⟨ht,hy⟩ ?_).le
      rwa [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
    · rw [h₀ (r,y) hy,h₀ (t,y) hy,sub_zero,norm_zero]
      positivity
  have hs : Function.support (fun y => u (r,y) - u (t,y)) ⊆ O := fun y hy => by
    by_contra h
    exact hy (by simp only [h₀ (r,y) h,h₀ (t,y) h,sub_zero])
  have he : ‖slice volume u r - slice volume u t‖ =
      (eLpNorm (fun y => u (r,y) - u (t,y)) 2 volume).toReal := by
    rw [Lp.norm_def]
    refine congrArg _ (eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans ?_))
    exact (coe_slice (h r hr)).sub (coe_slice (h t ht))
  have hn : eLpNorm (fun y => u (r,y) - u (t,y)) 2 volume ≤
      volume O ^ (1/2:ℝ) * ENNReal.ofReal (ε/k) := by
    rw [← eLpNorm_restrict_eq_of_support_subset hs]
    refine (eLpNorm_le_of_ae_bound (.of_forall hp)).trans_eq ?_
    rw [Measure.restrict_apply_univ,ENNReal.toReal_ofNat,one_div]
  have hf : volume O ^ (1/2:ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hV
  rw [dist_zero_right,norm_norm,he]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hf ENNReal.ofReal_ne_top) hn).trans_lt ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),mul_div_assoc',div_lt_iff₀ hk,
    mul_comm ε]
  exact mul_lt_mul_of_pos_right (lt_add_one _) hε

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The block sum of each slice is at most the uniform block sum. -/
theorem slice_blocks_le (C : Cutoff) (hS : 0 < S) (hu : ContinuousOn u 𝓧) (hO : IsCompact O)
    (h₀ : ∀ z : ℝ × R₂, z.2 ∉ O → u z = 0) (h : ∀ t ∈ Icc 0 S, MemLp (fun y => u (t,y)) 2 volume)
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    fixedRealFourier C ((h t ht).toLp fun y => u (t,y)) ≤ realFourier C ⊤ S u := by
  have he : slice volume u t = (h t ht).toLp fun y => u (t,y) :=
    slice_of_ae (h t ht).coeFn_toLp.symm
  rw [← he]
  exact ENNReal.tsum_le_tsum fun j => Bootstrap.Blocks.at_time C hS (compact_slices hu hO h₀ h)
    EventuallyEq.rfl ht j

end Slices

end Curvature.Optical.Alignment
