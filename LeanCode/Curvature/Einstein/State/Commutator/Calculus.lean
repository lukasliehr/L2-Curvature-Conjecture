import Curvature.Einstein.State.Commutator.Bound

/-!
# Spatial calculus on one slice

Peeling off one coordinate of a derivative of a coefficient leaves
a derivative of the coefficient function evaluated at G, applied to
a row of V. The multi-index bounds will count the latter as a state
factor with no derivative.

See `st:fd029-1:normalized-energy`.
-/

open Filter MeasureTheory Set Module
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration.Commutator
open Sobolev (axis MultiIndex)
open Weighted (degree)
open Mixed (derivs subindices unitIndex)
open Reduction (E State)

variable {L : Region} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f g : Domain → V}

theorem degree_split {β α : MultiIndex 3} (h : β ≤ α) :
    degree β + degree (α-β) = degree α := by
  rw [degree,degree,degree,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (h i)

theorem smooth_jet (hf : ContDiff ℝ ∞ f) (α : MultiIndex 3) : ContDiff ℝ ∞ (derivs axis α f) :=
  contDiffOn_univ.mp (Mixed.smooth_derivs axis hf.contDiffOn isOpen_univ α)

theorem jet_step (hf : ContDiff ℝ ∞ f) (α : MultiIndex 3) (i : Fin 3) (x : Domain) :
    derivs axis (α + unitIndex i) f x = fderiv ℝ (derivs axis α f) x (axis i) :=
  Mixed.derivs_step axis hf.contDiffOn isOpen_univ α i (mem_univ x)

theorem jet_space (hf : ContDiff ℝ ∞ f) (α : MultiIndex 3) (i : Fin 3) :
    derivs axis α (fun x => fderiv ℝ f x (axis i)) = derivs axis (α+unitIndex i) f := by
  induction α using Mixed.index_induction with
  | base =>
    funext x
    rw [jet_step hf,Mixed.derivs_zero,Mixed.derivs_zero]
  | step α j ih =>
    funext x
    have hg : ContDiff ℝ ∞ (fun x => fderiv ℝ f x (axis i)) :=
      (hf.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiff_const
    rw [jet_step hg,ih,add_right_comm α (unitIndex j),jet_step hf]

theorem jet_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (α : MultiIndex 3) :
    derivs axis α (fun x => f x - g x) = fun x => derivs axis α f x - derivs axis α g x := by
  induction α using Mixed.index_induction with
  | base => simp
  | step α i ih =>
    funext x
    rw [jet_step (hf.sub hg),ih,jet_step hf,jet_step hg]
    exact DFunLike.congr_fun (((smooth_jet hf α).differentiable (by simp) x).hasFDerivAt.sub
      ((smooth_jet hg α).differentiable (by simp) x).hasFDerivAt).fderiv (axis i)

theorem jet_sum {ι : Type*} (s : Finset ι) (f : ι → Domain → V)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (α : MultiIndex 3) :
    derivs axis α (fun x => ∑ i ∈ s, f i x) = fun x => ∑ i ∈ s, derivs axis α (f i) x := by
  induction α using Mixed.index_induction with
  | base => simp
  | step α j ih =>
    funext x
    have hsum : ContDiff ℝ ∞ (fun y => ∑ i ∈ s, f i y) := ContDiff.sum hf
    have hd (i) (hi : i ∈ s) := (smooth_jet (hf i hi) α).differentiable (by simp) x
    rw [jet_step hsum,ih,fderiv_fun_sum hd,sum_apply]
    exact Finset.sum_congr rfl fun i hi => (jet_step (hf i hi) α j x).symm

theorem jet_apply {A : Domain → V →L[ℝ] W} (hA : ContDiff ℝ ∞ A)
    (hf : ContDiff ℝ ∞ f) (α : MultiIndex 3) (x : Domain) :
    derivs axis α (fun z => A z (f z)) x = ∑ β ∈ subindices α,
      Mixed.binomial α β • derivs axis β A x (derivs axis (α-β) f x) :=
  Mixed.product_open (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) axis isOpen_univ
    hA.contDiffOn hf.contDiffOn α (mem_univ x)

theorem smooth_coeff (Z : Slice L) {A : E → W} (hA : ContDiffOn ℝ ∞ A Reduction.domain) :
    ContDiff ℝ ∞ (A ∘ Z.G) :=
  contDiffOn_univ.mp (hA.comp Z.smoothG.contDiffOn (fun x _ => Reduction.region_subset L (Z.values x)))

theorem coeff_derivative (Z : Slice L) {A : E → W} (hA : ContDiffOn ℝ ∞ A Reduction.domain)
    (α : MultiIndex 3) (i : Fin 3) :
    derivs axis (α+unitIndex i) (A ∘ Z.G) = derivs axis α
      (fun x => fderiv ℝ A (Z.G x) (Reduction.row i.succ (Z.V x))) := by
  rw [← jet_space (smooth_coeff Z hA)]
  apply congrArg (derivs axis α)
  funext x
  have ha := (hA.contDiffAt (Reduction.domain_open.mem_nhds
    (Reduction.region_subset L (Z.values x)))).differentiableAt (by simp)
  rw [fderiv_comp _ ha (Z.smoothG.differentiable (by simp) x),
    ContinuousLinearMap.comp_apply,Z.gradient]

theorem jet_linear (hf : ContDiff ℝ ∞ f) (A : V →L[ℝ] W) (α : MultiIndex 3) :
    derivs axis α (A ∘ f) = A ∘ derivs axis α f :=
  jets_linear (u := fun _ => f) (t := 0) A α hf

end Curvature.Einstein.Iteration.Commutator
