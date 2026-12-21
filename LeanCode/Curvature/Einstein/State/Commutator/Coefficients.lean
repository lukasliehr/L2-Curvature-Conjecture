import Curvature.Einstein.State.Commutator.Calculus

/-!
# Derivative count in the nonlinear coefficients

Every positive-order spatial derivative of a coefficient contains a
state factor. At least one derivative is absorbed by the identity for
the metric gradient. Two further applications of the Leibniz rule give
the quadratic source bound with at least two state factors.

See `st:fd029-1:normalized-energy`.
-/

open Filter MeasureTheory Set Module
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration.Commutator.Bound
open Sobolev (axis MultiIndex)
open Weighted (degree)
open Mixed (derivs subindices unitIndex)
open Reduction (E State)

variable (L : Region)

theorem coefficient_zero {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : E → W} (hA : ContDiffOn ℝ ∞ A Reduction.domain) :
    Bound 0 0 0 0 (fun Z : Slice L => A ∘ Z.G) := by
  obtain ⟨C,hC⟩ := (Reduction.region_compact L).exists_bound_of_continuousOn
    (hA.continuousOn.mono (Reduction.region_subset L))
  exact bounded (le_max_right C 0) fun Z x => (hC _ (Z.values x)).trans (le_max_left _ _)

private theorem coefficient_aux (r : ℕ) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : E → W} (hA : ContDiffOn ℝ ∞ A Reduction.domain)
    (α : MultiIndex 3) (hr : degree α ≤ r) :
    Bound (degree α - 1) 0 (min 1 (degree α)) (degree α)
      (fun Z : Slice L => derivs axis α (A ∘ Z.G)) := by
  induction r generalizing W α with
  | zero =>
    rw [Weighted.degree_eq_zero.mp (Nat.eq_zero_of_le_zero hr)]
    simpa [degree] using coefficient_zero L hA
  | succ r ih =>
    induction α using Mixed.index_induction with
    | base => simpa [degree] using coefficient_zero L hA
    | step α i _ =>
      rw [Weighted.degree_step] at hr ⊢
      have hd := hA.fderiv_of_isOpen Reduction.domain_open (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
      let T (β : MultiIndex 3) (Z : Slice L) (x : Domain) := Mixed.binomial α β •
        derivs axis β (fderiv ℝ A ∘ Z.G) x
          (Reduction.row i.succ (derivs axis (α-β) Z.V x))
      have ht (β) (hβ : β ∈ subindices α) :
          Bound (degree α + 1 - 1) 0 (min 1 (degree α + 1)) (degree α + 1) (T β) := by
        have hle := Mixed.mem_subindices.mp hβ
        have hb := (Weighted.degree_mono hle).trans (Nat.le_of_succ_le_succ hr)
        have h₁ := ih hd β hb
        have h₂ := (V_jet L (α-β)).linear (Reduction.row i.succ)
        have he := degree_split hle
        exact ((h₁.apply h₂).nsmul (Mixed.binomial α β)).mono
          (by omega) le_rfl (by omega) (by omega)
      refine (sum _ T ht).congr fun Z x => ?_
      rw [coeff_derivative Z hA]
      have he := jet_apply (smooth_coeff Z hd) ((Reduction.row i.succ).contDiff.comp Z.smoothV) α x
      exact he.trans (Finset.sum_congr rfl fun β _ => by
        rw [jet_linear Z.smoothV (Reduction.row i.succ)]; rfl)

theorem coefficient {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : E → W} (hA : ContDiffOn ℝ ∞ A Reduction.domain) (α : MultiIndex 3) :
    Bound (degree α - 1) 0 (min 1 (degree α)) (degree α)
      (fun Z : Slice L => derivs axis α (A ∘ Z.G)) :=
  coefficient_aux L (degree α) hA α le_rfl

theorem right_V {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : Slice L → Domain → State →L[ℝ] W} {n : ℕ}
    (hs : ∀ Z, ContDiff ℝ ∞ (A Z))
    (hA : ∀ α, Bound (degree α) 0 n (degree α + n)
      (fun Z => derivs axis α (A Z))) (α : MultiIndex 3) :
    Bound (degree α) 0 (n+1) (degree α + (n+1))
      (fun Z : Slice L => derivs axis α (fun x => A Z x (Z.V x))) := by
  let T (β : MultiIndex 3) (Z : Slice L) (x : Domain) := Mixed.binomial α β •
    derivs axis β (A Z) x (derivs axis (α-β) Z.V x)
  have ht (β) (hβ : β ∈ subindices α) :
      Bound (degree α) 0 (n+1) (degree α + (n+1)) (T β) := by
    have he := degree_split (Mixed.mem_subindices.mp hβ)
    exact (((hA β).apply (V_jet L (α-β))).nsmul (Mixed.binomial α β)).mono
      he.le le_rfl le_rfl (by omega)
  exact (sum _ T ht).congr fun Z x => jet_apply (hs Z) Z.smoothV α x

theorem quadratic (α : MultiIndex 3) :
    Bound (degree α) 0 2 (degree α + 2)
      (fun Z : Slice L => derivs axis α (fun x => Reduction.B (Z.G x) (Z.V x) (Z.V x))) := by
  have hc := fun Z : Slice L => smooth_coeff Z Reduction.B_smooth
  have h₀ (β : MultiIndex 3) :=
    (coefficient L Reduction.B_smooth β).mono (Nat.sub_le _ _) le_rfl
      (Nat.zero_le _) (Nat.le_refl _)
  exact right_V L (n := 1) (fun Z => (hc Z).clm_apply Z.smoothV)
    (right_V L (n := 0) hc h₀) α

end Curvature.Einstein.Iteration.Commutator.Bound
