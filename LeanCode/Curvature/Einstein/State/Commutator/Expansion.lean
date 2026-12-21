import Curvature.Einstein.State.Commutator.Coefficients

/-!
# Cancellation of the undifferentiated principal coefficient

In `st:fd029-1:normalized-energy`, the zero coefficient index cancels
the principal spatial term. Every remaining coefficient has a positive
multi-index. The one derivative saved there pays for the extra spatial
derivative on Y. This leaves at most one Y slot and at least two state
slots in each commuted product.
-/

open Filter MeasureTheory Set Module
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration.Commutator
open Sobolev (axis MultiIndex)
open Weighted (degree)
open Mixed (derivs subindices unitIndex)
open Reduction (E State)

variable {L : Region}

def principal (j : Fin 3) (Z : Slice L) (x : Domain) : State :=
  Reduction.P (Z.G x) j (fderiv ℝ Z.Y x (axis j))

def source (Z : Slice L) (x : Domain) : State :=
  Reduction.B (Z.G x) (Z.V x) (Z.V x) - ∑ j, principal j Z x

def commuted (α : MultiIndex 3) (j : Fin 3) (Z : Slice L) (x : Domain) : State :=
  derivs axis α (principal j Z) x -
    Reduction.P (Z.G x) j (fderiv ℝ (derivs axis α Z.Y) x (axis j))

def forcing (α : MultiIndex 3) (Z : Slice L) (x : Domain) : State :=
  Reduction.A₀ (Z.G x) (derivs axis α (source Z) x +
    ∑ j, Reduction.P (Z.G x) j (fderiv ℝ (derivs axis α Z.Y) x (axis j)))

theorem smooth_space (Z : Slice L) (j : Fin 3) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ Z.Y x (axis j)) :=
  (Z.smoothY.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiff_const

theorem smooth_principal (Z : Slice L) (j : Fin 3) : ContDiff ℝ ∞ (principal j Z) :=
  (smooth_coeff Z (Reduction.P_smooth j)).clm_apply (smooth_space Z j)

theorem smooth_quadratic (Z : Slice L) :
    ContDiff ℝ ∞ (fun x => Reduction.B (Z.G x) (Z.V x) (Z.V x)) :=
  ((smooth_coeff Z Reduction.B_smooth).clm_apply Z.smoothV).clm_apply Z.smoothV

theorem smooth_source (Z : Slice L) : ContDiff ℝ ∞ (source Z) :=
  (smooth_quadratic Z).sub (ContDiff.sum fun j _ => smooth_principal Z j)

theorem smooth_forcing (Z : Slice L) (α : MultiIndex 3) : ContDiff ℝ ∞ (forcing α Z) := by
  unfold forcing
  apply (smooth_coeff Z Reduction.A₀_smooth).clm_apply
  apply (smooth_jet (smooth_source Z) α).add
  apply ContDiff.sum
  intro j _
  exact (smooth_coeff Z (Reduction.P_smooth j)).clm_apply
    (((smooth_jet Z.smoothY α).fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiff_const)

theorem commuted_eq (Z : Slice L) (α : MultiIndex 3) (j : Fin 3) (x : Domain) :
    commuted α j Z x = ∑ β ∈ (subindices α).erase 0, Mixed.binomial α β •
      derivs axis β (fun y => Reduction.P (Z.G y) j) x (derivs axis (α-β+unitIndex j) Z.Y x) := by
  have he := jet_apply (smooth_coeff Z (Reduction.P_smooth j)) (smooth_space Z j) α x
  simp only [Function.comp_def,jet_space Z.smoothY] at he
  rw [← Finset.add_sum_erase (subindices α) _ (by simp : (0 : MultiIndex 3) ∈ subindices α),
    Mixed.binomial_zero,one_smul,Mixed.derivs_zero,show α - 0 = α from funext fun _ => rfl,jet_step Z.smoothY] at he
  unfold commuted principal
  rw [he,add_sub_cancel_left]

theorem forcing_eq (Z : Slice L) (α : MultiIndex 3) (x : Domain) :
    forcing α Z x =
      Reduction.A₀ (Z.G x) (derivs axis α (fun y => Reduction.B (Z.G y) (Z.V y) (Z.V y)) x -
        ∑ j, commuted α j Z x) := by
  have h := fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => smooth_principal Z j
  unfold forcing source
  rw [jet_sub (smooth_quadratic Z) (ContDiff.sum h),
    jet_sum _ (fun j => principal j Z) h]
  simp only [commuted,Finset.sum_sub_distrib]
  congr 1
  abel

namespace Bound
variable (L)

theorem principal_error (α : MultiIndex 3) (j : Fin 3) :
    Bound (L := L) (degree α) 1 2 (degree α + 2) (commuted α j) := by
  let T (β : MultiIndex 3) (Z : Slice L) (x : Domain) := Mixed.binomial α β •
    derivs axis β (fun y => Reduction.P (Z.G y) j) x (derivs axis (α-β+unitIndex j) Z.Y x)
  have ht (β) (hβ : β ∈ (subindices α).erase 0) :
      Bound (degree α) 1 2 (degree α + 2) (T β) := by
    obtain ⟨hne,hb⟩ := Finset.mem_erase.mp hβ
    have hn : degree β ≠ 0 := mt Weighted.degree_eq_zero.mp hne
    have he := degree_split (Mixed.mem_subindices.mp hb)
    have h₁ := coefficient L (Reduction.P_smooth j) β
    have h₂ := Y_jet L (α-β+unitIndex j)
    rw [Weighted.degree_step] at h₂
    exact ((h₁.apply h₂).nsmul (Mixed.binomial α β)).mono
      (by omega) le_rfl (by omega) (by omega)
  exact (sum _ T ht).congr fun Z x => commuted_eq Z α j x

theorem forcing_bound (α : MultiIndex 3) :
    Bound (L := L) (degree α) 1 2 (degree α + 2) (forcing α) := by
  have h₁ := (quadratic L α).mono le_rfl (Nat.zero_le 1) le_rfl le_rfl
  have h₂ := sum Finset.univ (commuted α) (fun j _ => principal_error L α j)
  have ha := coefficient_zero L Reduction.A₀_smooth
  have he := ha.apply (h₁.sub h₂)
  rw [zero_add,zero_add,zero_add,zero_add] at he
  exact he.congr fun Z x => forcing_eq Z α x

end Bound
end Curvature.Einstein.Iteration.Commutator
