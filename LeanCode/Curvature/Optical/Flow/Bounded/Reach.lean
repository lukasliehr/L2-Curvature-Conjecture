import Curvature.Optical.Endpoint
import Curvature.Optical.Flow.Smooth
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Bounded speed prevents loss of an endpoint

Step 2 of `st:fm119-1:bounded-flow`. The intersection of the
maximal time domain with the slab has a uniform time margin in
the maximal domain, since its graph lies in a fixed compact cylinder.
It is therefore both open and closed relative to the slab.
-/

open Filter Set Metric Curvature.Parabolic
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.BoundedFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : ℝ × E → E} {r s u t K : ℝ} {a : E}

theorem displacement {I : Set ℝ} {z : ℝ → E} {U : Set (ℝ × E)}
    (hz : Solution U V I z) (hb : ∀ t ∈ I, ∀ x, ‖V (t,x)‖ ≤ K)
    (hu : u ∈ I) (ht : t ∈ I) :
    ‖z t - z u‖ ≤ K * |t-u| := by
  rw [← Real.norm_eq_abs]
  exact (convex_iff_ordConnected.mpr hz.interval).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun t => V (t,z t)) hz.hasDerivWithinAt (fun t h => hb t h _) hu ht

private theorem covers {D : Set ℝ} (hd : IsOpen D) (hu : u ∈ Icc r s) (h : u ∈ D)
    (hm : ∃ ε > 0, ∀ t ∈ Icc r s ∩ D, Icc (t-ε) (t+ε) ⊆ D) :
    Icc r s ⊆ D := by
  haveI : PreconnectedSpace (Icc r s) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let J := (Subtype.val : Icc r s → ℝ) ⁻¹' D
  have ho : IsOpen J := hd.preimage continuous_subtype_val
  obtain ⟨ε,hε,he⟩ := hm
  have hc : IsClosed J := by
    refine isClosed_of_closure_subset fun t ht => ?_
    obtain ⟨v,hv,hdist⟩ := Metric.mem_closure_iff.mp ht ε hε
    rw [Subtype.dist_eq,Real.dist_eq,abs_lt] at hdist
    exact he v ⟨v.property,hv⟩
      (show t.val ∈ Icc (v.val-ε) (v.val+ε) from ⟨by linarith,by linarith⟩)
  have hall := (show IsClopen J from ⟨hc,ho⟩).eq_univ ⟨⟨u,hu⟩,h⟩
  intro t ht
  exact show (⟨t,ht⟩ : Icc r s) ∈ J from hall.symm ▸ mem_univ _

variable [FiniteDimensional ℝ E]

theorem reachable (hv : ContDiff ℝ ∞ V) (hk : 0 ≤ K)
    (hb : ∀ t ∈ Icc r s, ∀ x, ‖V (t,x)‖ ≤ K) (hu : u ∈ Icc r s) (a : E) :
    Icc r s ⊆ flowTime univ V u a := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  have hV := spatialRegular_of_smooth isOpen_univ hv.contDiffOn
  have h₀ := flow_initial isOpen_univ hV le_top (mem_univ (u,a))
  have hz := flow_solution isOpen_univ hV le_top (mem_univ (u,a))
  let I := Icc r s ∩ flowTime univ V u a
  have hi : u ∈ I := ⟨hu,h₀.1⟩
  have hw := hz.restrict (show I ⊆ _ from inter_subset_right) ⟨u,hi⟩
    (ordConnected_Icc.inter hz.interval)
  let Q := Icc r s ×ˢ closedBall a (K * (s-r))
  have hQ : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hgraph : ∀ t ∈ I, (t,trajectory univ V u a t) ∈ Q := by
    intro t ht
    have hh := displacement hw (fun t h => hb t h.1) hi ht
    rw [h₀.2] at hh
    refine ⟨ht.1,mem_closedBall.mpr ?_⟩
    rw [dist_eq_norm]
    have htu : |t-u| ≤ s-r := abs_le.mpr
      ⟨by linarith [ht.1.1,hu.2],by linarith [ht.1.2,hu.1]⟩
    exact hh.trans (mul_le_mul_of_nonneg_left htu hk)
  have hm := hw.compact_margin isOpen_univ hV le_top hQ (subset_univ Q) hi hgraph
  rw [h₀.2] at hm
  exact covers (isOpen_flowTime isOpen_univ hV le_top u a) hu h₀.1 hm

end Curvature.Optical.BoundedFlow
