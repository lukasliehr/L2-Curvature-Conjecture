import Curvature.Einstein.State.Composition.Superposition
import Curvature.Weighted.Products.Basic

/-!
# Time regularity of spatial derivatives of a smooth composition

Peel off one spatial derivative by the chain rule. In the remaining
multi-index product expansion, the coefficient factor has strictly
lower spatial order and the metric factor is another spatial jet.
The induction is uniform over the coefficient target.

See `st:fd029-3:jet-products`.
-/

open Filter MeasureTheory Module Set
open scoped BoundedContinuousFunction ContDiff Topology
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex)
open Mixed (unitIndex)
open Weighted (degree)

universe u v

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {I : Set ℝ} {k : ℕ∞} {G : Field V}

theorem derivs_repeated {f : Domain → V} (hf : ContDiff ℝ ∞ f)
    (α β : MultiIndex 3) :
    Mixed.derivs axis α (Mixed.derivs axis β f) = Mixed.derivs axis (β+α) f := by
  induction α using Mixed.index_induction with
  | base => simp
  | step α i ih =>
    funext x
    have hg := Mixed.smooth_derivs axis hf.contDiffOn isOpen_univ β
    rw [Mixed.derivs_step axis hg isOpen_univ α i (mem_univ x),
      ← add_assoc, Mixed.derivs_step axis hf.contDiffOn isOpen_univ _ i (mem_univ x),ih]

theorem BoundedJets.takeJet (hG : BoundedJets I k G) (β : MultiIndex 3) :
    BoundedJets I k (jets β G) := by
  refine ⟨fun t ht => contDiffOn_univ.mp
    (Mixed.smooth_derivs axis (hG.smooth t ht).contDiffOn isOpen_univ β),fun α => ?_⟩
  exact (hG.bounded (β+α)).congr fun t ht x => congrFun (derivs_repeated (hG.smooth t ht) α β).symm x

theorem BoundedJets.derivs (hG : BoundedJets I k G) (i : Fin 3) :
    BoundedJets I k (jets (unitIndex i) G) := hG.takeJet _

theorem BCPath.clm_jet {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : Field (V →L[ℝ] W)} {α : MultiIndex 3}
    (hG : BoundedJets I k G) (hs : ∀ t ∈ I, ContDiff ℝ ∞ (A t))
    (hA : ∀ β ≤ α, BCPath I k (jets β A)) :
    BCPath I k (jets α (fun t x => A t x (G t x))) := by
  let f (β : MultiIndex 3) (t : ℝ) (x : Domain) :=
    Mixed.binomial α β • (jets β A t x) (jets (α-β) G t x)
  have H (β) (hβ : β ∈ Mixed.subindices α) : BCPath I k (f β) :=
    ((hA β (Mixed.mem_subindices.mp hβ)).clm_apply (hG.bounded (α-β))).smul _
  refine (BCPath.sum (f := f) (Mixed.subindices α) H).congr fun t ht x => ?_
  exact (Mixed.product_open (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) axis isOpen_univ
    (hs _ ht).contDiffOn (hG.smooth _ ht).contDiffOn α (mem_univ x)).symm

namespace Superposition

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem step {f : V → W} (hG : BoundedJets I k G) (hf : ContDiff ℝ ∞ f)
    (α : MultiIndex 3) (i : Fin 3)
    (hD : ∀ β ≤ α, BCPath I k (jets β (fun t x => fderiv ℝ f (G t x)))) :
    BCPath I k (jets (α + unitIndex i) (fun t x => f (G t x))) := by
  have H := BCPath.clm_jet (hG.derivs i)
    (fun t ht => (smooth_derivative hf).comp (hG.smooth _ ht)) hD
  refine H.congr fun t ht x => ?_
  have h₁ := hG.smooth t ht
  have he : (fun y => fderiv ℝ f (G t y) (jets (unitIndex i) G t y)) =
      Mixed.derivs axis (unitIndex i) (f ∘ G t) := by
    funext y
    simp only [jets,Mixed.derivs_axis,Weighted.coordinateDirections_unit,Sobolev.directional]
    rw [fderiv_comp _ (hf.differentiable (by simp) _) (h₁.differentiable (by simp) _)]
    rfl
  change Mixed.derivs axis α (fun y => fderiv ℝ f (G t y)
    (jets (unitIndex i) G t y)) x = Mixed.derivs axis (α + unitIndex i) (f ∘ G t) x
  rw [he,derivs_repeated (hf.comp h₁),add_comm]

private theorem bounded_finite (m : ℕ) {W : Type (max u v)} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : V → W} (hG : BoundedJets I k G) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (α : MultiIndex 3) (hα : degree α ≤ m) :
    BCPath I k (jets α (fun t x => f (G t x))) := by
  induction m generalizing W α with
  | zero =>
    rw [Weighted.degree_eq_zero.mp (Nat.eq_zero_of_le_zero hα)]
    exact (hG.value.smooth_comp hf hc).congr fun t _ x => by rw [jets,Mixed.derivs_zero]
  | succ m ih =>
    induction α using Mixed.index_induction with
    | base => exact (hG.value.smooth_comp hf hc).congr fun t _ x => by rw [jets,Mixed.derivs_zero]
    | step α i _ =>
      rw [Weighted.degree_step] at hα
      apply step hG hf α i
      exact fun β hβ => ih (smooth_derivative hf) (hc.fderiv ℝ) β
        ((Weighted.degree_mono hβ).trans (Nat.le_of_succ_le_succ hα))

theorem bounded {f : V → W} (hG : BoundedJets I k G)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (α : MultiIndex 3) :
    BCPath I k (jets α (fun t x => f (G t x))) := by
  induction α using Mixed.index_induction with
  | base => exact (hG.value.smooth_comp hf hc).congr fun t _ x => by rw [jets,Mixed.derivs_zero]
  | step α i _ =>
    exact step hG hf α i fun β hβ =>
      bounded_finite (degree α) hG (smooth_derivative hf) (hc.fderiv ℝ) β (Weighted.degree_mono hβ)

end Superposition

theorem BoundedJets.smooth_comp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hG : BoundedJets I k G) {f : V → W} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    BoundedJets I k (fun t x => f (G t x)) :=
  ⟨fun _ ht => hf.comp (hG.smooth _ ht),Superposition.bounded hG hf hc⟩

end Curvature.Einstein.Iteration
