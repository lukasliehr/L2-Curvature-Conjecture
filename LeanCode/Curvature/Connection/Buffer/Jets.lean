import Curvature.Weighted.WeakCalculus.Product
import Curvature.Analysis.MixedProduct.Open
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Finite spatial jets on the whole coordinate space

The product identity in Lemma 39.7 uses just r derivatives of each
factor. Every intermediate partial commutation below is made at a
degree no greater than that available order.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology BoundedContinuousFunction
noncomputable section

namespace Curvature.Connection.Buffer

open Weighted (X Index JetIndex degree)
open Mixed (derivs subindices unitIndex word binomial)
open Sobolev (axis)

abbrev Tuple (r : ℕ) (E : Type*) := PiLp 1 (fun _ : JetIndex r => E)

def zero (r : ℕ) : JetIndex r := ⟨0,by simp⟩

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r k : ℕ} {f : X → E} {g : X → F} {α β : Index}

def project (α : JetIndex r) : Tuple r E →L[ℝ] E :=
  PiLp.proj 1 (fun _ : JetIndex r => E) α

def join (L : JetIndex r → E →L[ℝ] F) : E →L[ℝ] Tuple r F :=
  (PiLp.continuousLinearEquiv 1 ℝ (fun _ : JetIndex r => F)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi L)

theorem left_degree (hβ : β ∈ subindices α) : degree β ≤ degree α :=
  Weighted.degree_mono (Mixed.mem_subindices.mp hβ)

theorem right_degree (α β : Index) : degree (α-β) ≤ degree α :=
  Finset.sum_le_sum fun _ _ => Nat.sub_le _ _

theorem regular (hf : ContDiff ℝ r f) (hα : k + degree α ≤ r) :
    ContDiff ℝ k (derivs axis α f) := by
  rw [Mixed.derivs_axis]
  exact contDiffOn_univ.mp (Sobolev.directional_contDiffOn isOpen_univ hf.contDiffOn
    (by rw [Sobolev.coordinateDirections_length]; exact hα))

theorem diff (hf : ContDiff ℝ r f) (hα : degree α < r) :
    Differentiable ℝ (derivs axis α f) :=
  (regular (k := 1) hf (by omega)).differentiable (by simp)

theorem step (hf : ContDiff ℝ r f) (hα : degree α < r) (i : Fin 3) (x : X) :
    derivs axis (α + unitIndex i) f x = fderiv ℝ (derivs axis α f) x (axis i) := by
  have hp := (Mixed.word_add_perm α i).map axis
  have hl : ((word (α + unitIndex i)).map axis).length ≤ r := by
    have h := (Sobolev.coordinateDirections_perm (word (α + unitIndex i))).length_eq
    rw [Mixed.multiplicity_word,Sobolev.coordinateDirections_length] at h
    rw [h]
    exact (Weighted.degree_step α i).trans_le hα
  exact Sobolev.directional_perm isOpen_univ hf.contDiffOn hl hp (mem_univ x)

theorem repeated (hf : ContDiff ℝ r f) (h : degree β + degree α ≤ r) :
    derivs axis α (derivs axis β f) = derivs axis (β+α) f := by
  induction α using Mixed.index_induction with
  | base => simp
  | step α i ih =>
    rw [Weighted.degree_step] at h
    have hu : degree (β+α) < r := by
      rw [degree,Pi.add_def,Finset.sum_add_distrib]
      unfold degree at h
      omega
    funext x
    rw [step (regular hf (k := degree α + 1) (by omega)) (Nat.lt_succ_self _),
      ← add_assoc, step hf hu,ih (by omega)]

private theorem term (B : E →L[ℝ] F →L[ℝ] G) {x : X} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (c : ℕ) (v : X) :
    fderiv ℝ (fun y => c • B (f y) (g y)) x v =
      c • (B (f x) (fderiv ℝ g x v) + B (fderiv ℝ f x v) (g x)) := by
  have h := (B.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).const_smul c
  exact congrArg (fun A : X →L[ℝ] G => A v) h.fderiv

theorem product (B : E →L[ℝ] F →L[ℝ] G) (hf : ContDiff ℝ r f) (hg : ContDiff ℝ r g)
    (hα : degree α ≤ r) :
    derivs axis α (fun y => B (f y) (g y)) =
      fun x => ∑ β ∈ subindices α, binomial α β • B (derivs axis β f x)
        (derivs axis (α-β) g x) := by
  induction α using Mixed.index_induction with
  | base => simp [show (0 : Index) - 0 = 0 from funext fun _ => rfl]
  | step α i ih =>
    rw [Weighted.degree_step] at hα
    funext x
    have hdf (β : Index) (hβ : β ∈ subindices α) :=
      diff hf ((left_degree hβ).trans_lt hα) x
    have hdg (β : Index) := diff hg ((right_degree α β).trans_lt hα) x
    let T (β : Index) (y : X) :=
      binomial α β • B (derivs axis β f y) (derivs axis (α - β) g y)
    have ht (β : Index) (hβ : β ∈ subindices α) : DifferentiableAt ℝ (T β) x :=
      ((B.hasFDerivAt_of_bilinear (hdf β hβ).hasFDerivAt (hdg β).hasFDerivAt).const_smul
        (binomial α β)).differentiableAt
    rw [step (f := fun y => B (f y) (g y)) ((B.contDiff.comp hf).clm_apply hg) hα,ih (Nat.le_of_succ_le hα),
      fderiv_fun_sum ht, sum_apply,
      Mixed.sum_binomial_step α i (fun β γ => B (derivs axis β f x) (derivs axis γ g x))]
    refine Finset.sum_congr rfl fun β hβ => ?_
    unfold T
    rw [term B (hdf β hβ) (hdg β),step hf ((left_degree hβ).trans_lt hα),
      step hg ((right_degree α β).trans_lt hα)]

end Curvature.Connection.Buffer
