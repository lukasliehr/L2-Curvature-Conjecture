import Curvature.Elliptic.GradientEstimates.CorrectionH1

/-!
# Gaining one derivative in the global elliptic equation

In `st:elliptic:potential-window:gradient` the order-j derivatives of
the original gradient occur as the gradients of homogeneous energy
elements. The translated equation produces their next derivatives
before the sharp estimate is applied.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Elliptic.GradientEstimates
open Sobolev Mixed QuotientEnergy
open Weighted (degree degree_step)

variable {j : ℕ} {a b M : ℝ} {D : MultiIndex 3 → Field Point}
    {q : Field Mat} {G F : Field Point} {r : Field ℝ} {u : DotH1 ℝ ℝ}

theorem equation_congr {V J : Field Point} {s : Field ℝ}
    (he : Equation q G r F) (hg : G =ᵐ[volume] V) (hr : r =ᵐ[volume] s)
    (hf : F =ᵐ[volume] J) : Equation q V s J := by
  intro φ
  refine Eq.trans ?_ ((he φ).trans ?_)
  · apply integral_congr_ae
    filter_upwards [hg] with x hx
    simp only [act,hx]
  · congr 1
    · exact integral_congr_ae (hr.mono fun _ hx => by simp only [hx])
    · exact integral_congr_ae (hf.mono fun _ hx => by simp only [hx])

theorem order_energy {α : MultiIndex 3}
    (hD : ∀ γ, degree γ ≤ degree α → MemLp (D γ) 2 volume)
    (hG : ∀ γ, degree γ ≤ degree α → HasWeakPartial ⊤ γ u.gradient (D γ)) :
    ∃ w : DotH1 ℝ ℝ, HasWeakPartial ⊤ α u.value w.value ∧ D α =ᵐ[volume] w.gradient := by
  induction α using index_induction with
  | base =>
    have hh := (weakPartial_zero_iff.mp (hG 0 le_rfl)).2
    exact ⟨u,weakPartial_zero_iff.mpr ⟨u.weak.1,EventuallyEq.rfl⟩,by simpa using hh.symm⟩
  | step α i _ =>
    have hl : degree α ≤ degree (α+unitIndex i) := by simp
    exact energy_representative u.weak (hG _ hl) (hG _ le_rfl) (hD _ hl) (hD _ le_rfl)

theorem gain (h : Ellipticity q a b M)
    (hb : ∀ β : MultiIndex 3, β ≠ 0 → degree β ≤ j+1 →
      ∀ᵐ x ∂volume, ‖euclideanOperator (derivs axis β q x)‖ ≤ M)
    (he : Equation q u.gradient r F)
    (hD : ∀ γ, degree γ ≤ j → MemLp (D γ) 2 volume)
    (hG : ∀ γ, degree γ ≤ j → HasWeakPartial ⊤ γ u.gradient (D γ))
    {α : MultiIndex 3} (hα : degree α = j)
    {s : Field ℝ} {J : Field Point}
    (hs : MemLp s 2 volume) (hr : HasWeakPartial ⊤ α r s)
    (hj : MemLp J 2 volume) (hf : HasWeakPartial ⊤ α F J)
    (hd : ∀ i, ∃ V, Partial ⊤ i J V ∧ MemLp V 2 volume) (k : Index) :
    ∃ V, HasWeakPartial ⊤ (α+unitIndex k) u.gradient V ∧ MemLp V 2 volume := by
  subst j
  obtain ⟨hc,U,hU⟩ := corrected_h1 h.smooth h.nonneg hb hD hG rfl hj hd
  obtain ⟨w,-,hw⟩ := order_energy (α:=α) hD hG
  have he' := equation_order he h.smooth hG hr hf (mem_action h (hD _ le_rfl)) hc hj
  have he'' := equation_congr he' hw hs.coeFn_toLp.symm hU.symm
  obtain ⟨H,hH⟩ := quotient_energy h he''
  have ha : Partial ⊤ k (D α) (rowD H k) := by
    have hu : Partial ⊤ k w.gradient (rowD H k) := by
      rw [← hH.gradient]
      exact H.weak.2 k
    exact hu.congr (ae_restrict_of_ae hw.symm) EventuallyEq.rfl
  exact ⟨_,((HasWeakDeriv.append (hG _ le_rfl) ha).perm
    (Weighted.coordinateDirections_step α k).symm),row_mem H k⟩

end Curvature.Elliptic.GradientEstimates
