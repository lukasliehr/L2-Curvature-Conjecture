import Curvature.Einstein.WeightedSobolev.Bounds
import Curvature.Extension.Ball.Density.Approximation
import Curvature.Weighted.Components

/-!
# Weighted Sobolev inequality in component sums

Lemma `st:einstein-b:weighted-sobolev`. The two Euclidean estimates
are `truncated_sobolev` and `weighted_sobolev`. For the entry sums,
scalar projection commutes with the weak gradient, and the length
of each row is at most the sum of its three entry lengths.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Einstein
open Sobolev (Domain Gradient HasWeakGradient S₃)
open Weighted (weight coordinate)
open Weights

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {u : Domain 3 → E} {G : Domain 3 → Gradient 3 E} {R : ℝ}

private theorem component_sum (w : Domain 3 → ℝ)
    (hu : MemLp u 2) (hw : HasWeakGradient ⊤ u G) (hG : MemLp G 2) (hW : MemLp (w • G) 2)
    (hs : ∀ {f : Domain 3 → ℝ} {D : Domain 3 → Gradient 3 ℝ}, MemLp f 2 →
      HasWeakGradient ⊤ f D → MemLp D 2 → MemLp (w • D) 2 →
        eLpNorm (w • f) 6 volume ≤ ENNReal.ofReal S₃ *
          (eLpNorm (w • D) 2 volume + eLpNorm f 2 volume)) :
    ∑ i, eLpNorm (fun x => w x * b.repr (u x) i) 6 volume ≤ ENNReal.ofReal S₃ *
      ((∑ i, ∑ j, eLpNorm (fun x => w x * b.repr (G x j) i) 2 volume) +
        ∑ i, eLpNorm (fun x => b.repr (u x) i) 2 volume) := by
  letI := FiniteDimensional.complete ℝ E
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let f := coordinate b i ∘ u
  let D (x : Domain 3) : Gradient 3 ℝ := WithLp.toLp 2 fun j => coordinate b i (G x j)
  have hf : MemLp f 2 := hu.continuousLinearMap_comp (coordinate b i)
  have hd : HasWeakGradient ⊤ f D :=
    ⟨(hf.locallyIntegrable (by norm_num)).locallyIntegrableOn _,
      fun j => (hw.2 j).postcomp (coordinate b i)⟩
  have hm : MemLp D 2 := memLp_piLp_iff.mpr fun j =>
    (hG.eval_piLp j).continuousLinearMap_comp (coordinate b i)
  have hD : MemLp (w • D) 2 := by
    refine memLp_piLp_iff.mpr fun j =>
      ((hW.eval_piLp j).continuousLinearMap_comp (coordinate b i)).ae_eq (.of_forall fun x => ?_)
    exact map_smul (coordinate b i) (w x) (G x j)
  have hle := Extension.Ball.Density.eLpNorm_gradient_le_sum (G := w • D)
    (by norm_num : (1:ℝ≥0∞) ≤ 2) (fun j => (hD.eval_piLp j).1)
  exact (hs hf hd hm hD).trans (mul_le_mul_right (add_le_add_left hle _) _)

theorem truncated_sobolev_components (hR : 1 ≤ R)
    (hu : MemLp u 2) (hw : HasWeakGradient ⊤ u G) (hG : MemLp G 2) :
    ∑ i, eLpNorm (fun x => truncated R x * b.repr (u x) i) 6 volume ≤ ENNReal.ofReal S₃ *
      ((∑ i, ∑ j, eLpNorm (fun x => truncated R x * b.repr (G x j) i) 2 volume) +
        ∑ i, eLpNorm (fun x => b.repr (u x) i) 2 volume) :=
  component_sum b _ hu hw hG (truncated_mem hR hG)
    (fun hf hd hm _ => (truncated_sobolev hR hf hd hm).2)

theorem weighted_sobolev_components
    (hu : MemLp u 2) (hw : HasWeakGradient ⊤ u G) (hG : MemLp G 2) (hW : MemLp (weight • G) 2) :
    ∑ i, eLpNorm (fun x => weight x * b.repr (u x) i) 6 volume ≤ ENNReal.ofReal S₃ *
      ((∑ i, ∑ j, eLpNorm (fun x => weight x * b.repr (G x j) i) 2 volume) +
        ∑ i, eLpNorm (fun x => b.repr (u x) i) 2 volume) :=
  component_sum b _ hu hw hG hW (fun hf hd hm h => (weighted_sobolev hf hd hm h).2)

end Curvature.Einstein
