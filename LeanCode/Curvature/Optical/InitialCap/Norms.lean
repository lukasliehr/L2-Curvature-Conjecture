import Curvature.Optical.Bootstrap.Joint.Cap.Leaf
import Curvature.Optical.InitialCap.Comparison
import Curvature.Optical.InitialCap.Transfer

/-!
# Norms of tensors in the root frame

For `st:fd096-3:frame`. Both norms are infinite outside the square
integrable tensors. On the latter the sharp leaf with the same frame
compares the interpolation and heat norms with the Fourier norms of the
entries, for each real tensor type.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.InitialCap

open Sharp (X Cutoff)
open Sharp.Frame (Leaf ListSpace)
open Sharp.Euclidean (realSize)
open Heat (Profiles)
open Heat.Plane (Comparable)
open Heat.Parameter (Lists)
open Bootstrap
open CutTrace (listSize)
open Planar.Bands (fixedHeat fixedRealFourier comparisonCost comparisonCost_ge_one)

open scoped Sharp.Frame.Leaf
attribute [local instance] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1200000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K M s : ℝ} {m : ℝ≥0∞} {a b r : ℕ}

open scoped Classical in
/-- The planar Sobolev norm of an array, infinite outside L². -/
def fourierSize (s : ℝ) (f : X → E) : ℝ≥0∞ :=
  if h : MemLp f 2 volume then realSize s (h.toLp f) else ⊤

open scoped Classical in
/-- The Fourier sum of blocks of an array, infinite outside L². -/
def fourierBlocks (C : Cutoff) (f : X → E) : ℝ≥0∞ :=
  if h : MemLp f 2 volume then fixedRealFourier C (h.toLp f) else ⊤

open scoped Classical in
/-- The heat sum of a tensor on a leaf, infinite outside L². -/
def heatBlocks (p : Profiles) (L : Leaf K m) (F : X → Tensor X a b) : ℝ≥0∞ :=
  if h : MemLp (L.list F) 2 L.P.μ then Blocks.dy p L (L.read (a+b) (h.toLp _)) else ⊤

theorem heatBlocks_field (p : Profiles) (L : Leaf K m) (F : Bootstrap.Field b) :
    heatBlocks p L F = Blocks.coordinate p L F := rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem mem_area (P : Comparable K) (f : X → E) : MemLp f 2 P.μ ↔ MemLp f 2 volume := by
  have hf : AEStronglyMeasurable f P.μ ↔ AEStronglyMeasurable f volume :=
    ⟨fun h => h.mono_ac P.volume_ac,fun h => h.mono_ac (withDensity_absolutelyContinuous _ _)⟩
  have h₁ := (Sharp.Frame.leaf_two P f).1
  have h₂ := (Sharp.Frame.leaf_two P f).2
  exact ⟨fun h => ⟨hf.mp h.1,h₂.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2)⟩,
    fun h => ⟨hf.mpr h.1,h₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2)⟩⟩

theorem read_class (L : Leaf K m) {f : X → ListSpace r} (h : MemLp f 2 L.P.μ) :
    L.read r (h.toLp f) = ((mem_area L.P f).mp h).toLp f := by
  have hh : ⇑(h.toLp f) =ᵐ[volume] f := L.P.ae_iff.mp h.coeFn_toLp
  exact Lp.ext ((L.read_ae _ _).trans (hh.trans (MemLp.coeFn_toLp _).symm))

theorem fractional_fourier (L : Leaf K) (hs : s ∈ Ioo (0:ℝ) 1) (F : X → Tensor X a b) :
    fourierSize s (L.list F) ≤ ENNReal.ofReal (Sharp.Frame.frameFactor K (a+b) s) *
      Planar.fractional L s F ∧
    Planar.fractional L s F ≤ ENNReal.ofReal (Sharp.Frame.frameFactor K (a+b) s) *
      fourierSize s (L.list F) := by
  have hp := ENNReal.ofReal_pos.mpr (Sharp.Frame.frameFactor_pos L.P.pos (a+b) hs)
  by_cases h : MemLp (L.list F) 2 L.P.μ
  · rw [Planar.fractional,dif_pos h,fourierSize,dif_pos ((mem_area _ _).mp h),← read_class L h]
    refine ⟨L.fractional_read (a+b) hs _,?_⟩
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      L.fractional_unread (a+b) hs (L.read (a+b) (h.toLp _))
  · rw [Planar.fractional_outside _ _ _ h,fourierSize,dif_neg (mt (mem_area _ _).mpr h),
      ENNReal.mul_top hp.ne']
    exact ⟨le_rfl,le_rfl⟩

theorem heat_fourier (C : Cutoff) (p : Profiles) (L : Leaf K) (hL : L.density)
    (F : X → Tensor X a b) :
    fourierBlocks C (L.list F) ≤ ENNReal.ofReal (comparisonCost K (a+b) p) * heatBlocks p L F ∧
    heatBlocks p L F ≤ ENNReal.ofReal (comparisonCost K (a+b) p) *
      fourierBlocks C (L.list F) := by
  have hp := ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le
    (comparisonCost_ge_one p L.P.one_le (a+b)))
  by_cases h : MemLp (L.list F) 2 L.P.μ
  · rw [heatBlocks,dif_pos h,fourierBlocks,dif_pos ((mem_area _ _).mp h),
      Joint.Cap.dy_eq,← read_class L h]
    have hh := Planar.Besov.fixed p C L hL (h.toLp _)
    exact ⟨hh.2,(ENNReal.inv_mul_le_iff hp.ne' ENNReal.ofReal_ne_top).mp hh.1⟩
  · rw [heatBlocks,dif_neg h,fourierBlocks,dif_neg (mt (mem_area _ _).mpr h),
      ENNReal.mul_top hp.ne']
    exact ⟨le_rfl,le_rfl⟩

theorem same_heat (p : Profiles) {K M : ℝ} {m n : ℝ≥0∞} (L : Leaf K m) (R : Leaf M n)
    (hg : L.P.g = R.P.g) (he : L.e = R.e) (F : X → Tensor X a b) :
    heatBlocks p L F = heatBlocks p R F := by
  have hl : L.list F = R.list F := funext fun x => by
    change Sharp.Frame.components (L.e x) a b (F x) = Sharp.Frame.components (R.e x) a b (F x)
    rw [he]
  by_cases h : MemLp (L.list F) 2 volume
  · have h' : MemLp (R.list F) 2 volume := hl ▸ h
    rw [heatBlocks,dif_pos ((mem_area _ _).mpr h),heatBlocks,dif_pos ((mem_area _ _).mpr h'),
      read_class,read_class,same_dy p L R hg he]
    exact congrArg _ (MemLp.toLp_congr _ _ (.of_forall fun x => congrFun hl x))
  · have h' : ¬MemLp (R.list F) 2 volume := fun h' => h (hl.symm ▸ h')
    rw [heatBlocks,dif_neg (mt (mem_area _ _).mp h),heatBlocks,dif_neg (mt (mem_area _ _).mp h')]

/-- The intrinsic norms of a tensor of type `(a,b)` in the root frame and
the Fourier norms of its entries. Both sides may be infinite. The first
constant depends on the order, and neither one depends on the metric. -/
theorem norm_comparison (C : Cutoff) (p : Profiles) (M : ℝ) (a b : ℕ) :
    (∀ s ∈ Ioo (0:ℝ) 1, ∃ A : ℝ, 0 < A ∧ ∀ P : Comparable M,
      listSize (1/2) (slopes P.matrix) ≤ ENNReal.ofReal M → ∀ F : X → Tensor X a b,
        fourierSize s ((Root.leaf P).list F) ≤
          ENNReal.ofReal A * Planar.fractional (Root.leaf P) s F ∧
        Planar.fractional (Root.leaf P) s F ≤
          ENNReal.ofReal A * fourierSize s ((Root.leaf P).list F)) ∧
    ∃ A : ℝ, 0 < A ∧ ∀ P : Comparable M,
      listSize (1/2) (slopes P.matrix) ≤ ENNReal.ofReal M → ∀ F : X → Tensor X a b,
        fourierBlocks C ((Root.leaf P).list F) ≤
          ENNReal.ofReal A * heatBlocks p (Root.leaf P) F ∧
        heatBlocks p (Root.leaf P) F ≤
          ENNReal.ofReal A * fourierBlocks C ((Root.leaf P).list F) := by
  obtain ⟨K,hK,hL⟩ := static_leaf M
  by_cases hM : 1 ≤ M
  swap
  · exact ⟨fun _ _ => ⟨1,one_pos,fun P => (hM P.one_le).elim⟩,1,one_pos,
      fun P => (hM P.one_le).elim⟩
  have hp : 0 < K := (zero_lt_one.trans_le hM).trans_le hK
  have hl {P : Comparable M} {L : Leaf K} (he : L.e = Root.frame P) (F : X → Tensor X a b) :
      L.list F = (Root.leaf P).list F := funext fun x => by
    change Sharp.Frame.components (L.e x) a b (F x) = _
    rw [he]
    rfl
  refine ⟨fun s hs => ⟨Sharp.Frame.frameFactor K (a+b) s,Sharp.Frame.frameFactor_pos hp _ hs,
    fun P hP F => ?_⟩,comparisonCost K (a+b) p,zero_lt_one.trans_le
      (comparisonCost_ge_one p (hM.trans hK) _),fun P hP F => ?_⟩
  · obtain ⟨L,-,hg,he⟩ := hL P hP
    rw [← same_graph L (Root.leaf P) hg he F s,← hl he F]
    exact fractional_fourier L hs F
  · obtain ⟨L,hd,hg,he⟩ := hL P hP
    rw [← same_heat p L (Root.leaf P) hg he F,← hl he F]
    exact heat_fourier C p L hd F

end Curvature.Optical.InitialCap
