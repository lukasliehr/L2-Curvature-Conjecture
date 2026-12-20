import Curvature.Elliptic.GradientEstimates.Energy

/-!
# First-order membership of the differentiated flux correction

In `st:elliptic:potential-window:gradient` every nonzero Leibniz term
leaves a derivative to spare on the gradient field. Differentiating its
matrix factor requires at most one more bounded coefficient derivative.
-/

open Filter MeasureTheory Set Finset
open scoped ENNReal ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Elliptic.GradientEstimates
open Sobolev Mixed QuotientEnergy
open Weighted (degree degree_step)

variable {j : ℕ} {α : MultiIndex 3} {M : ℝ} {D : MultiIndex 3 → Field Point}
    {q : Field Mat} {G : Field Point}

theorem correction_partial (hq : ContDiff ℝ ∞ q) (hM : 0 ≤ M)
    (hb : ∀ β : MultiIndex 3, β ≠ 0 → degree β ≤ j+1 →
      ∀ᵐ x ∂volume, ‖euclideanOperator (derivs axis β q x)‖ ≤ M)
    (hD : ∀ γ, degree γ ≤ j → MemLp (D γ) 2 volume)
    (hG : ∀ γ, degree γ ≤ j → HasWeakPartial ⊤ γ G (D γ)) (hα : degree α = j) (i : Index) :
    ∃ V, Partial ⊤ i (correction q D α) V ∧ MemLp V 2 volume := by
  let T := (subindices α).erase 0
  let A := fun β γ => act (derivs axis β q) (D γ)
  let W := fun β => (binomial α β : ℝ) • (A β (α-β + unitIndex i) + A (β + unitIndex i) (α-β))
  have hs (β) := contDiffOn_univ.mp (smooth_derivs axis hq.contDiffOn isOpen_univ β)
  have ha (β γ) (hne : β ≠ 0) (hβ : degree β ≤ j+1) (hγ : degree γ ≤ j) :
      MemLp (A β γ) 2 volume :=
    (derivative_action (hs β).continuous (hb β hne hβ) hM (hD γ hγ)).1
  have he (β) (ht : β ∈ T) : degree (α-β) + 1 ≤ j := by
    cases j with
    | zero =>
      simp [T,Weighted.degree_eq_zero.mp hα] at ht
    | succ m => exact Nat.succ_le_succ (lower_degree hα ht)
  have hm (β) (ht : β ∈ T) : MemLp (W β) 2 volume := by
    have hu := he β ht
    obtain ⟨hne,h⟩ := mem_erase.mp ht
    have hβ := (Weighted.degree_mono (mem_subindices.mp h)).trans_eq hα
    exact ((ha β _ hne (by omega) (by rwa [degree_step])).add
      (ha (β+unitIndex i) _ (by intro h'; have := Weighted.degree_eq_zero.mpr h'; simp at this)
        (by rw [degree_step]; omega) (by omega))).const_smul _
  refine ⟨fun x => ∑ β ∈ T, W β x, ?_, memLp_finsetSum _ hm⟩
  let U := fun β => (binomial α β : ℝ) • A β (α-β)
  have hu : correction q D α = fun x => ∑ β ∈ T, U β x :=
    funext fun _ => Finset.sum_apply _ _ _
  rw [hu]
  apply HasWeakDeriv.finset_sum
  intro β ht
  have h₀ := he β ht
  have h₁ : Partial ⊤ i (D (α-β)) (D (α-β+unitIndex i)) :=
    HasWeakDeriv.of_append (hG _ (by omega))
      (HasWeakDeriv.perm (hG _ (by rwa [degree_step])) (Weighted.coordinateDirections_step _ _))
  have hh := (spatial_first (DifferenceQuotient.matrixAction 3) (hs β) h₁).smul (binomial α β : ℝ)
  refine hh.congr EventuallyEq.rfl (.of_forall fun x => ?_)
  dsimp only [W,A,act,Pi.smul_apply,Pi.add_apply]
  rw [derivs_step axis hq.contDiffOn isOpen_univ β i (mem_univ x)]
  rfl

theorem corrected_h1 (hq : ContDiff ℝ ∞ q) (hM : 0 ≤ M)
    (hb : ∀ β : MultiIndex 3, β ≠ 0 → degree β ≤ j+1 →
      ∀ᵐ x ∂volume, ‖euclideanOperator (derivs axis β q x)‖ ≤ M)
    (hD : ∀ γ, degree γ ≤ j → MemLp (D γ) 2 volume)
    (hG : ∀ γ, degree γ ≤ j → HasWeakPartial ⊤ γ G (D γ)) (hα : degree α = j)
    {J : Field Point} (hj : MemLp J 2 volume)
    (hd : ∀ i, ∃ V, Partial ⊤ i J V ∧ MemLp V 2 volume) :
    MemLp (correction q D α) 2 volume ∧
      ∃ U : H1 ℝ Point, ⇑U.value =ᵐ[volume] J + correction q D α := by
  have hc : MemLp (correction q D α) 2 volume := by
    cases j with
    | zero =>
      rw [Weighted.degree_eq_zero.mp hα]
      simp [correction]
    | succ m =>
      exact (correction_bound hq hM (fun β hn he => hb β hn (by omega))
        (fun γ hγ => hD γ (by omega)) hα).1
  choose V hv hm using correction_partial hq hM hb hD hG hα
  choose W hw hn using hd
  let T : Field (Form Point) := fun x => WithLp.toLp 2 fun i => W i x + V i x
  have ht : MemLp T 2 volume := memLp_piLp_iff.mpr fun i => (hn i).add (hm i)
  have hg : WeakGradient ⊤ (J + correction q D α) T :=
    ⟨((hj.add hc).locallyIntegrable (by norm_num)).locallyIntegrableOn _,fun i => (hw i).add (hv i)⟩
  exact ⟨hc,_,(H1.ofWeak_ae ℝ (hj.add hc) ht hg).1⟩

end Curvature.Elliptic.GradientEstimates
