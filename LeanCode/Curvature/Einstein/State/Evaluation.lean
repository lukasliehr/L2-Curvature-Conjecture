import Curvature.Einstein.State.Basic
import Curvature.Sobolev.RealOperators

/-!
# Spatial evaluation on all-order paths

For Definition 27.33 and Lemma 27.34, two additional orders suffice in
dimension three. Differentiating the spatial representative is the
same as applying the corresponding bounded linear Fourier multiplier
and then taking its continuous representative.

See `st:fd029-3:state`, `st:fd029-3:jet-products`.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex Hs L2Class)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {I : Set ℝ} {k : ℕ∞} {u : Field V}

def jetMap (α : MultiIndex 3) (m : ℕ) (hm : (∑ i, α i) + 2 ≤ m) :
    Order V m →L[ℝ] (Domain →ᵇ V) :=
  (Hs.representativeMap (d := 3) (s := (m:ℝ) - ↑(∑ i, α i)) (by
    have hu : (↑(∑ i, α i) : ℝ) + 2 ≤ m := by exact_mod_cast hm
    norm_num at hu ⊢; linarith)).comp (Hs.derivativeOp (m:ℝ) α)

theorem jetMap_apply (α : MultiIndex 3) (m : ℕ) (hm : (∑ i, α i) + 2 ≤ m)
    (w : Order V m) :
    ⇑(jetMap α m hm w) = Mixed.derivs axis α (Hs.realRepresentative w) := by
  have he : (↑(∑ i, α i) : ℝ) + (↑(3:ℕ):ℝ)/2 < m := by
    have hu : (↑(∑ i, α i) : ℝ) + 2 ≤ m := by exact_mod_cast hm
    norm_num at hu ⊢; linarith
  rw [Mixed.derivs_axis,Hs.real_partial_representative he w le_rfl]
  rfl

namespace Curve

variable (h : Curve I k u)

theorem jetMap_eq (α : MultiIndex 3) (m : ℕ) (hm : (∑ i, α i) + 2 ≤ m)
    {t : ℝ} (ht : t ∈ I) :
    ⇑(jetMap α m hm (h.atOrder m t)) = jets α u t := by
  rw [jetMap_apply,h.representative m (by omega) ht]
  rfl

include h in
theorem boundedJets : BoundedJets I k u := by
  refine ⟨fun _ ht => h.smooth ht,fun α => ?_⟩
  let m := (∑ i, α i) + 2
  exact ⟨fun t => jetMap α m le_rfl (h.atOrder m t),
    (jetMap (V := V) α m le_rfl).contDiff.comp_contDiffOn (h.regular m),
    fun _ ht => h.jetMap_eq α m le_rfl ht⟩

include h in
theorem boundedValue : BCPath I k u := by
  have he : jets 0 u = u := funext fun _ => Mixed.derivs_zero _ _
  rw [← he]
  exact h.boundedJets.bounded 0

include h in
theorem evaluate (x : Domain) : ContDiffOn ℝ k (fun t => u t x) I := by
  obtain ⟨w,hw,he⟩ := h.boundedValue
  exact ((BoundedContinuousFunction.evalCLM ℝ x : (Domain →ᵇ V) →L[ℝ] V).contDiff.comp_contDiffOn hw).congr
    fun t ht => congrFun (he t ht).symm x

include h in
theorem joint : ContinuousOn (Function.uncurry u) (I ×ˢ univ) := by
  obtain ⟨w,hw,he⟩ := h.boundedValue
  have h₁ : ContinuousOn (fun p : ℝ × Domain => w p.1) (I ×ˢ univ) :=
    hw.continuousOn.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  exact (continuous_eval.comp_continuousOn (h₁.prodMk continuous_snd.continuousOn)).congr
    fun p hp => congrFun (he p.1 hp.1).symm p.2

end Curve
end Curvature.Einstein.Iteration
