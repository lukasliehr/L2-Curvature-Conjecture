import Curvature.Green.Capacity.Chain.Constants

/-!
# Comparing Euclidean means along a chain

Lemma `st:green:chain-poincare`. Measure the difference of two
constants on the actual overlap, and only divide by the positive
minimum overlap after taking the two local L² bounds.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal Topology ContDiff Manifold Real
noncomputable section

namespace Curvature.Green.Capacity.Chain

open Harmonic (X volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} {ι : Type*} [Fintype ι] (P : Chain g ι)
    (hg : IsRiemannian I g) {f : M → ℝ}

def size (f : M → ℝ) :=
  (eLpNorm (hg.differentialNorm f) 2 ((volumeMeasure hg).restrict P.region)).toReal

theorem size_eq (hf : ContMDiff I R 1 f) :
    ENNReal.ofReal (P.size hg f) =
      eLpNorm (hg.differentialNorm f) 2 ((volumeMeasure hg).restrict P.region) := by
  letI : IsLocallyFiniteMeasure (volumeMeasure hg) :=
    (hg.toSmoothMetric.volumeMeasure_properties _).1
  apply ENNReal.ofReal_toReal
  let K := ⋃ i, (P.patch i).cap
  have hk : IsCompact K := isCompact_iUnion fun i => (P.patch i).compact
  have hu : P.region ⊆ K := iUnion_mono fun i => (P.patch i).subset
  exact ((compact_mem hk (hg.continuous_differentialNorm hf).continuousOn 2).mono_measure
    (Measure.restrict_mono_set _ hu)).2.ne

theorem on_subset (hf : ContMDiff I R 1 f) (i : ι) {U : Set M} (hU : U ⊆ (P.patch i).region) :
    eLpNorm (fun x => f x - (P.patch i).mean f) 2 ((volumeMeasure hg).restrict U) ≤
      ENNReal.ofReal ((P.patch i).cost * P.size hg f) := by
  rw [ENNReal.ofReal_mul (P.patch i).cost_pos.le,P.size_eq hg hf]
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hU)).trans
    (((P.patch i).poincare hg hf).trans
      (mul_le_mul_right (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (P.sub i))) _))

theorem overlap_bound (hf : ContMDiff I R 1 f) {i j : ι} (hn : i ≠ j)
    (he : ((P.patch i).region ∩ (P.patch j).region).Nonempty) :
    |(P.patch i).mean f - (P.patch j).mean f| ≤
      2 * P.largest / √(P.ε hg) * P.size hg f := by
  let V := (P.patch i).region ∩ (P.patch j).region
  let μ := (volumeMeasure hg).restrict V
  let u (k : ι) (x : M) := f x - (P.patch k).mean f
  let a := (P.patch i).mean f - (P.patch j).mean f
  have hm (k) : AEStronglyMeasurable (u k) μ :=
    (hf.continuous.sub continuous_const).aestronglyMeasurable
  have hs : 0 ≤ P.size hg f := ENNReal.toReal_nonneg
  have hl := P.largest_pos
  have hb (k) (hk : V ⊆ (P.patch k).region) :
      eLpNorm (u k) 2 μ ≤ ENNReal.ofReal (P.largest * P.size hg f) :=
    (P.on_subset hg hf k hk).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (P.cost_le k) hs))
  have hd := (eLpNorm_sub_le (hm j) (hm i) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
    (add_le_add (hb _ inter_subset_right) (hb _ inter_subset_left))
  have hx : u j - u i = fun _ => a := by
    funext x
    simp only [u,a,Pi.sub_apply]
    ring
  rw [hx,const_two (P.overlap_finite hg i j),← ENNReal.ofReal_add (by positivity)
    (by positivity),← two_mul,← mul_assoc] at hd
  rw [div_mul_eq_mul_div,le_div_iff₀ (Real.sqrt_pos.mpr (P.ε_pos hg))]
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (P.ε_le hg hn he)) (abs_nonneg _)).trans
    ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hd)

theorem mean_bound (hf : ContMDiff I R 1 f) (i : ι) :
    |(P.patch i).mean f - (P.patch P.first).mean f| ≤ P.drift hg * P.size hg f := by
  have hh := P.largest_pos
  have hs : 0 ≤ P.size hg f := ENNReal.toReal_nonneg
  exact (P.connected.bound (fun k => (P.patch k).mean f)
    (a := 2 * P.largest / √(P.ε hg) * P.size hg f) (by positivity)
    (fun _ _ => P.overlap_bound hg hf) i).trans_eq (by unfold drift; ring)

end Curvature.Green.Capacity.Chain
