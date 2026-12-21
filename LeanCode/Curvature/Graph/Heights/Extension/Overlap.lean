import Curvature.Graph.Heights.Extension.Product

/-!
# Partitions supported on a compact overlap

The zero extension rule is used on the overlap, followed by
vanishing of every derivative off the support. No derivative
of the sharp indicator occurs at the boundary.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Heights.Compact
open Weighted (LocalSobolev derivative JetIndex Region vol)
open Sobolev (axis)
open Mixed (unitIndex)
open Labels.Compact (length)
open Extension.Ball.Density (eLpNorm_gradient_le_sum)

set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false


variable {T : OpenPartialHomeomorph X X} {K : Set X} {η : X → ℝ}

theorem overlap (hk : IsCompact K) (hs : K ⊆ T.source)
    (hT : ContDiffOn ℝ ∞ T T.source) (hi : ContDiffOn ℝ 1 T.symm T.target)
    (hη : ContDiffOn ℝ ∞ η T.source) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ {f z : X → ℝ}, LocalSobolev ⊤ 2 f → weakSize ⊤ 4 f univ < ⊤ →
      (∀ x ∈ T.source, z x = η x * f (T x)) → (∀ x ∉ K, z x = 0) →
      LocalSobolev ⊤ 2 z ∧ weakSize ⊤ 4 z univ ≤ B * weakSize ⊤ 4 f univ := by
  choose B hB hb using product_bound hk hs hT hi hη
  refine ⟨∑ a, B a,ENNReal.sum_lt_top.mpr (fun _ _ => hB _),fun {f z} hf hn he hz => ?_⟩
  let v (x : X) := η x • f (T x)
  have ht := localW2_two.mp (((Labels.Compact.restrict_weak hf (tgt T)).comp
    le_rfl hT hi).localW2)
  have hv : LocalSobolev (src T) 2 v := ht.mul_smooth hη
  have hh : v =ᵐ[volume.restrict (T.source \ K)] 0 :=
    (ae_restrict_mem (T.open_source.measurableSet.diff hk.measurableSet)).mono
      fun x hx => (he x hx.1).symm.trans (hz x hx.2)
  have he' : z = T.source.indicator v := by
    funext x
    by_cases hx : x ∈ T.source
    · exact (he x hx).trans (indicator_of_mem hx v).symm
    · exact (hz x (fun h => hx (hs h))).trans (indicator_of_notMem hx v).symm
  have hl : LocalSobolev ⊤ 2 z := by rw [he']; exact hv.extend_closed hk.isClosed hs hh
  refine ⟨hl,?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  have hd : derivative ⊤ a.val z =ᵐ[volume] T.source.indicator (derivative (src T) a.val v) := by
    rw [he']
    exact hv.derivative_extend_closed hk.isClosed hs hh (Weighted.mem_indices.mp a.property)
  rw [Measure.restrict_univ,eLpNorm_congr_ae (supported_partial hl hk.isClosed hz a),
    eLpNorm_indicator_eq_eLpNorm_restrict hk.measurableSet]
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (hb a hf hn)
  filter_upwards [ae_restrict_of_ae hd,ae_restrict_mem hk.measurableSet] with x hx hx'
  exact hx.trans (indicator_of_mem (hs hx') (derivative (src T) a.val v))

end Curvature.Graph.Heights.Compact
