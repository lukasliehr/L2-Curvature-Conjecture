import Curvature.Einstein.State.Composition.Chain
import Curvature.Einstein.Reduction

/-!
# Smooth coefficient composition in the path spaces

For `st:fd029-3:jet-products`, smoothness on an open neighbourhood
of the compact range suffices. The input field and all its spatial
jets have the given time regularity in supremum norm. No uniform
bound on the metric outside the time interval is used.
-/

open Filter MeasureTheory Module Set
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {I : Set ℝ} {k : ℕ∞}
    {G : Field V} {H : Field W}

theorem BoundedJets.congr {G' : Field V} (hG : BoundedJets I k G)
    (he : ∀ t ∈ I, ∀ x, G t x = G' t x) : BoundedJets I k G' := by
  refine ⟨fun t ht => ?_,fun α => (hG.bounded α).congr fun t ht x => ?_⟩
  · rw [← funext (he t ht)]
    exact hG.smooth _ ht
  · rw [jets,jets,funext (he t ht)]

theorem BoundedJets.clm_apply {A : Field (V →L[ℝ] W)}
    (hA : BoundedJets I k A) (hG : BoundedJets I k G) :
    BoundedJets I k (fun t x => A t x (G t x)) :=
  ⟨fun _ ht => (hA.smooth _ ht).clm_apply (hG.smooth _ ht),
    fun _ => BCPath.clm_jet hG hA.smooth (fun β _ => hA.bounded β)⟩

theorem BoundedJets.comp [FiniteDimensional ℝ V] (hG : BoundedJets I k G)
    {K U : Set V} {A : V → W} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hA : ContDiffOn ℝ ∞ A U) (hv : ∀ t ∈ I, ∀ x, G t x ∈ K) :
    BoundedJets I k (fun t x => A (G t x)) := by
  obtain ⟨F,hF,hc,he,_⟩ := Reduction.smooth_extension hK hU hKU hA
  exact (hG.smooth_comp hF hc).congr fun t ht x => he.self_of_nhdsSet (hv t ht x)

theorem BoundedJets.coefficient {G : Field Reduction.E} {L : Region}
    (hG : BoundedJets I k G) {A : Reduction.E → W}
    (hA : ContDiffOn ℝ ∞ A Reduction.domain)
    (hv : ∀ t ∈ I, ∀ x, Reduction.decode (G t x) ∈ L.carrier) :
    BoundedJets I k (fun t x => A (G t x)) :=
  hG.comp (Reduction.region_compact L) Reduction.domain_open (Reduction.region_subset L) hA hv

theorem BoundedJets.reduced {G : Field Reduction.E} {L : Region}
    (hG : BoundedJets I k G) (hv : ∀ t ∈ I, ∀ x, Reduction.decode (G t x) ∈ L.carrier) :
    BoundedJets I k (fun t x => Reduction.A₀ (G t x)) ∧
    (∀ j, BoundedJets I k (fun t x => Reduction.A (G t x) j)) ∧
    (∀ j, BoundedJets I k (fun t x => Reduction.P (G t x) j)) ∧
    BoundedJets I k (fun t x => Reduction.B (G t x)) :=
  ⟨hG.coefficient Reduction.A₀_smooth hv,fun j => hG.coefficient (Reduction.A_smooth j) hv,
    fun j => hG.coefficient (Reduction.P_smooth j) hv,hG.coefficient Reduction.B_smooth hv⟩

end Curvature.Einstein.Iteration
