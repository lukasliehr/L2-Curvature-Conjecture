import Curvature.Einstein.State.Product.Basic
import Curvature.Analysis.MixedProduct

/-!
# Spatial Leibniz rules for L² paths

For `st:fd029-3:jet-products`, derivatives of a product with a bounded
field are finite sums of L² paths. Smoothness is classical in space,
with the time regularity of each weak representative proved separately.
-/

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff Topology
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex)
open Mixed (derivs subindices binomial)

/-- Spatial smoothness together with the time condition on every jet. -/
def L2Jets (I : Set ℝ) (k : ℕ∞) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Field F) : Prop :=
  (∀ t ∈ I, ContDiff ℝ ∞ (u t)) ∧ ∀ α, L2Path I k (jets α u)

namespace L2Jets

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {I : Set ℝ} {k : ℕ∞} {u w : Field F} {a : Field E}

theorem congr (hu : L2Jets I k u) (he : ∀ t ∈ I, ∀ x, u t x = w t x) :
    L2Jets I k w := by
  refine ⟨fun t ht => ?_,fun α => (hu.2 α).congr ?_⟩
  · rw [← funext (he t ht)]
    exact hu.1 t ht
  · intro t ht x
    rw [jets,jets,funext (he t ht)]

theorem bilinear (hu : L2Jets I k u) (B : E →L[ℝ] F →L[ℝ] V) (ha : BoundedJets I k a) :
    L2Jets I k (fun t x => B (a t x) (u t x)) := by
  refine ⟨fun t ht => (B.contDiff.comp (ha.smooth t ht)).clm_apply (hu.1 t ht),fun α => ?_⟩
  let f := fun β t x => binomial α β • B (jets β a t x) (jets (α-β) u t x)
  have hc : ∀ β ∈ subindices α, L2Path I k (f β) :=
    fun β _ => ((hu.2 (α-β)).bilinear B (ha.bounded β)).smul (binomial α β)
  apply (L2Path.sum (subindices α) hc).congr
  intro t ht x
  exact (Mixed.product_open B axis isOpen_univ
    (ha.smooth t ht).contDiffOn (hu.1 t ht).contDiffOn α (mem_univ x)).symm

variable {ι : Type*}

private theorem jet_sum (s : Finset ι) (f : ι → Domain → V)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (α : MultiIndex 3) :
    derivs axis α (fun y => ∑ i ∈ s, f i y) = fun y => ∑ i ∈ s, derivs axis α (f i) y := by
  induction α using Mixed.index_induction with
  | base => simp
  | step α j ih =>
    funext x
    have hc (i) (hi : i ∈ s) : DifferentiableAt ℝ (derivs axis α (f i)) x :=
      (contDiffOn_univ.mp (Mixed.smooth_derivs axis (hf i hi).contDiffOn isOpen_univ α)).differentiable (by simp) x
    have hsum : ContDiff ℝ ∞ (fun y => ∑ i ∈ s, f i y) := ContDiff.sum hf
    rw [Mixed.derivs_step axis hsum.contDiffOn isOpen_univ α j (mem_univ x),ih,
      fderiv_fun_sum hc,sum_apply]
    exact Finset.sum_congr rfl fun i hi =>
      (Mixed.derivs_step axis (hf i hi).contDiffOn isOpen_univ α j (mem_univ x)).symm

theorem sum (s : Finset ι) {f : ι → Field V} (h : ∀ i ∈ s, L2Jets I k (f i)) :
    L2Jets I k (fun t x => ∑ i ∈ s, f i t x) := by
  refine ⟨fun t ht => ContDiff.sum fun i hi => (h i hi).1 t ht,fun α => ?_⟩
  have hh : ∀ i ∈ s, L2Path I k (jets α (f i)) := fun i hi => (h i hi).2 α
  apply (L2Path.sum s hh).congr
  intro t ht x
  exact congrFun (jet_sum s (fun i => f i t) (fun i hi => (h i hi).1 t ht) α).symm x

end L2Jets
end Curvature.Einstein.Iteration
