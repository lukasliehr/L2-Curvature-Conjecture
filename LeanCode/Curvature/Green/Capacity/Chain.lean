import Curvature.Green.Capacity.Chain.Means
import Curvature.Green.Capacity.Chain.Rotate

/-!
# Poincaré inequality on a chain of coordinate cubes

Lemma `st:green:chain-poincare`. Keep the actual local Euclidean
means and the minimum positive overlap. The number of steps in a
chain of m cubes is at most m − 1. In particular a singleton family
has no overlap contribution.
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

theorem piece (hf : ContMDiff I R 1 f) (i : ι) :
    eLpNorm (fun x => f x - (P.patch P.first).mean f) 2
      ((volumeMeasure hg).restrict (P.patch i).region) ≤
    ENNReal.ofReal ((P.patch i).cost + P.drift hg * √((volumeMeasure hg).real (P.patch i).region)) *
      ENNReal.ofReal (P.size hg f) := by
  let c := (P.patch i).mean f
  let b := (P.patch P.first).mean f
  let V := (volumeMeasure hg).real (P.patch i).region
  have hh : (fun x => f x - b) = (fun x => f x - c) + (fun _ => c-b) := by
    funext x
    simp
  have hs : 0 ≤ P.size hg f := ENNReal.toReal_nonneg
  have ht := P.drift_nonneg hg
  have hc := (P.patch i).cost_pos
  rw [hh]
  refine (eLpNorm_add_le (hf.continuous.sub continuous_const).aestronglyMeasurable
    aestronglyMeasurable_const (by norm_num)).trans ?_
  rw [const_two ((P.patch i).finite hg),← ENNReal.ofReal_mul (by positivity),
    add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (P.on_subset hg hf i Subset.rfl) (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_right (P.mean_bound hg hf i) (Real.sqrt_nonneg V)).trans_eq (by ring)))

theorem poincare (hf : ContMDiff I R 1 f) :
    eLpNorm (fun x => f x - (P.patch P.first).mean f) 2 ((volumeMeasure hg).restrict P.region) ≤
      ENNReal.ofReal (P.cost hg) * eLpNorm (hg.differentialNorm f) 2
        ((volumeMeasure hg).restrict P.region) := by
  refine (finite_union_two (volumeMeasure hg) (fun i => (P.patch i).region) _).trans ?_
  rw [← P.size_eq hg hf,cost,ENNReal.ofReal_sum_of_nonneg,Finset.sum_mul]
  · exact Finset.sum_le_sum fun i _ => P.piece hg hf i
  · exact fun i _ => add_nonneg (P.patch i).cost_pos.le
      (mul_nonneg (P.drift_nonneg hg) (Real.sqrt_nonneg _))

end Curvature.Green.Capacity.Chain
