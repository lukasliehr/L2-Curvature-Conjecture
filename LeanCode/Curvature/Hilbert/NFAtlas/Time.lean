import Curvature.Hilbert.NFAtlas.Squares
import Curvature.Calculus.TimeIntegral

/-!
# Propagation of each square integral

The source has an integrable majorant before the time integration.
Apply the increment estimate on the exact smaller target and then
add the known initial derivative. No square integrability of the
metric derivative at the later time is assumed.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior Region)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
open Extension.Classical (Wnorm MemW classicalPartial MatArray)
open Weighted (JetIndex vol Index)
open Sobolev (classicalGradient)

namespace NFAtlas
open Mixed (derivs unitIndex subindices binomial)
open Weighted (degree)
open Sobolev (axis)

def gSize (q : ℕ) (W B : ℝ) := sourceSize q W B * W + W

theorem gSize_nonneg (q : ℕ) {W B : ℝ} (hw : 1 ≤ W) (hb : 1 ≤ B) :
    0 ≤ gSize q W B :=
  add_nonneg (mul_nonneg (sourceSize_nonneg q W hb) (zero_le_one.trans hw))
    (zero_le_one.trans hw)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}
    [MeasurableSpace M] [BorelSpace M] {A : Atlas M N} {d : ℝ} (F : Family A 0 d 0)
    (t : ℝ) (ht : t ∈ Icc 0 d) (i : Fin (N+1))
    {m q : ℕ} {B W : ℝ} {x : X} (a b : Fin 3)

include ht in
theorem metric_two (h : F.Limited q W) (hB : 1 ≤ B) (hi : Inputs F q B)
    {α : Index} (hα : degree α ≤ q) (l : Fin 3) :
    eLpNorm (classicalPartial (α+unitIndex l) (metricEntry F i a b t)) 2 (vol (Ω i)) ≤
      ENNReal.ofReal (gSize q W B) := by
  let β := α + unitIndex l
  let f (s : ℝ) := classicalPartial β (metricEntry F i a b s)
  let v (s : ℝ) := classicalPartial β (source F i a b s)
  have hc := sourceSize_nonneg q W hB
  have hw := zero_le_one.trans h.one
  have hs := Set.prod_mono (Set.Subset.refl (Icc 0 d)) (A.subset i)
  have ha : ContinuousOn (Function.uncurry f) (Icc 0 d ×ˢ (Ω i : Set X)) :=
    (metric_regular F i a b β).mono hs
  have hb : ContinuousOn (Function.uncurry v) (Icc 0 d ×ˢ (Ω i : Set X)) :=
    (source_regular F i a b β).mono hs
  have hd (x) (hx : x ∈ Ω i) (s) (hu : s ∈ Ioo 0 d) :
      HasDerivAt (fun z => f z x) (v s x) s :=
    (increment F i a b (Ioo_subset_Icc_self hu) β (A.subset i hx)).2.hasDerivAt
      (Icc_mem_nhds hu.1 hu.2)
  have hm (s) (hu : s ∈ Icc 0 d) :
      MemLp (v s) 2 (vol (Ω i)) ∧ lpNorm (v s) 2 (vol (Ω i)) ≤ sourceSize q W B := by
    have hu' := source_two F s hu i a b h hB hi
      (show degree β ≤ q+1 by unfold β; rw [Weighted.degree_step]; omega)
    have hv : AEStronglyMeasurable (v s) (vol (Ω i)) :=
      ((regular (A.chart i).open_target (source_smooth F s hu i a b) β).continuousOn.mono
        (A.subset i)).aestronglyMeasurable (Ω i).isOpen.measurableSet
    rw [← toReal_eLpNorm hv]
    exact ⟨⟨hv,hu'.trans_lt ENNReal.ofReal_lt_top⟩,ENNReal.toReal_le_of_le_ofReal hc hu'⟩
  obtain ⟨hh,hbound⟩ := Calculus.time_integral (Ω i).isOpen ha hb hd (.inl rfl) hc hm ht F.base_mem
  have he : eLpNorm (f t - f 0) 2 (vol (Ω i)) ≤ ENNReal.ofReal (sourceSize q W B * W) := by
    rw [← ofReal_lpNorm hh]
    refine ENNReal.ofReal_le_ofReal (hbound.trans (mul_le_mul_of_nonneg_left ?_ hc))
    rw [sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans h.time
  have h₀ : AEStronglyMeasurable (f 0) (vol (Ω i)) :=
    ((regular (A.chart i).open_target (metric_smooth F 0 F.base_mem i a b) β).continuousOn.mono
      (A.subset i)).aestronglyMeasurable (Ω i).isOpen.measurableSet
  have ht' := eLpNorm_add_le hh.1 h₀ (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [sub_add_cancel] at ht'
  rw [gSize,ENNReal.ofReal_add (mul_nonneg hc hw) hw]
  exact ht'.trans (add_le_add he (initial_two F i a b h hα l))

end NFAtlas
end Curvature.ClassicalLapse
