import Curvature.Elliptic.GradientEstimates.Gain

/-!
# Global square-integrability of the higher gradient derivatives

For `st:elliptic:potential-window:gradient` use the same representatives
in every application of the one-derivative gain. Every derivative at
the new order is obtained from a derivative at the preceding order.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Elliptic.GradientEstimates

open Sobolev Mixed QuotientEnergy
open Weighted (degree degree_step derivative)

variable {j m : ℕ} {a b M : ℝ} {q : Field Mat} {F : L2Field Point} {r : L2Field ℝ}
    {u : DotH1 ℝ ℝ}

section Representatives
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : L2Field E} {α : MultiIndex 3}

def jet (f : L2Field E) (α : MultiIndex 3) : Field E := derivative ⊤ α f

theorem jet_mem (h : HasL2Partials m f) (hα : degree α ≤ m) :
    MemLp (jet f α) 2 volume := by
  obtain ⟨g,hg⟩ := h α (Weighted.mem_indices.mpr hα)
  have he := Weighted.derivative_unique hg
  rw [Weighted.vol_top] at he
  exact (Lp.memLp g).ae_eq he.symm

omit [CompleteSpace E] in
theorem jet_weak (h : HasL2Partials m f) (hα : degree α ≤ m) :
    HasWeakPartial ⊤ α f (jet f α) := by
  obtain ⟨g,hg⟩ := h α (Weighted.mem_indices.mpr hα)
  exact Weighted.derivative_spec hg

theorem jet_partial (h : HasL2Partials (m+1) f) (hα : degree α ≤ m) (k : Index) :
    ∃ V, Partial ⊤ k (jet f α) V ∧ MemLp V 2 volume := by
  have he : degree (α+unitIndex k) ≤ m+1 := by rwa [degree_step,Nat.add_le_add_iff_right]
  exact ⟨_,HasWeakDeriv.of_append (jet_weak h (hα.trans (Nat.le_succ _)))
    (HasWeakDeriv.perm (jet_weak h he) (Weighted.coordinateDirections_step _ _)), jet_mem h he⟩

end Representatives

theorem gradient_regular (h : Ellipticity q a b M)
    (hb : ∀ β : MultiIndex 3, β ≠ 0 → degree β ≤ m+1 →
      ∀ᵐ x ∂volume, ‖euclideanOperator (derivs axis β q x)‖ ≤ M)
    (he : Equation q u.gradient r F) (hr : HasL2Partials m r) (hf : HasL2Partials (m+1) F)
    (hj : j ≤ m+1) : HasL2Partials j u.gradient := by
  induction j with
  | zero =>
    intro α hα
    rw [Weighted.degree_eq_zero.mp (Nat.eq_zero_of_le_zero (Weighted.mem_indices.mp hα))]
    exact ⟨u.gradient,weakPartial_zero_iff.mpr ⟨((Lp.memLp u.gradient).locallyIntegrable
      (by norm_num)).locallyIntegrableOn _,EventuallyEq.rfl⟩⟩
  | succ j ih =>
    have prev := ih (by omega)
    intro γ hγ
    by_cases h₀ : degree γ ≤ j
    · exact prev γ (Weighted.mem_indices.mpr h₀)
    have h₁ : degree γ = j+1 := by have := Weighted.mem_indices.mp hγ; omega
    obtain ⟨α,k,rfl⟩ : ∃ α k, γ = α + unitIndex k := by
      induction γ using index_induction with
      | base => simp at h₁
      | step α i _ => exact ⟨α,i,rfl⟩
    rw [degree_step,Nat.add_right_cancel_iff] at h₁
    have hα : degree α ≤ m := by omega
    have hα' : degree α ≤ m+1 := by omega
    obtain ⟨V,hV,hm⟩ := gain (D := jet u.gradient) h
      (fun β hn hd => hb β hn (by omega)) he (fun _ => jet_mem prev)
      (fun _ => jet_weak prev) h₁ (jet_mem hr hα) (jet_weak hr hα)
      (jet_mem hf hα') (jet_weak hf hα') (jet_partial hf hα) k
    exact ⟨hm.toLp V,HasWeakDeriv.congr hV EventuallyEq.rfl
      (ae_restrict_of_ae hm.coeFn_toLp.symm)⟩

end Curvature.Elliptic.GradientEstimates
