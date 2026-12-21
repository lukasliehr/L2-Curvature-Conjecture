import Curvature.Bel.Null.Contraction

/-!
# The outgoing flux and its five determining components

Proposition 19.14 (`sc:bel:null-flux`). No incoming alpha term
occurs in the expression for the outgoing flux.
-/

open Module
noncomputable section

namespace Curvature.Bel.Null

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {b : Basis Slot ℝ V} {F G : Tensor V 0 4} {L : V ≃ₗ[ℝ] Dual ℝ V}
    {o : Orientation ℝ V Slot}

def density (b : Basis Slot ℝ V) (F : Tensor V 0 4) (L : V ≃ₗ[ℝ] Dual ℝ V)
    (o : Orientation ℝ V Slot) : ℝ :=
  value (Q L o F) (b 0) (b 0) (b 0) (outgoing b)

def good (b : Basis Slot ℝ V) (F : Tensor V 0 4) (L : V ≃ₗ[ℝ] Dual ℝ V)
    (o : Orientation ℝ V Slot) : ℝ :=
  squareSq (alpha b F) + vectorSq (beta b F) + vectorSq (betaBar b F) +
    rho b F ^ 2 + sigma b F L o ^ 2

variable (h : IsWeyl L F) (hb : Observer.LorentzFrame L.toLinearMap b 0) (ho : b.orientation = o)
include h hb ho

theorem density_eq :
    density b F L o = energy (WeylArray.E (entries b F)) (WeylArray.H (entries b F)) +
      flux (WeylArray.E (entries b F)) (WeylArray.H (entries b F)) 2 := by
  have hc := Q_components h hb ho
  rw [entries_leftDual hb ho,(h.entries hb).dual_blocks.1] at hc
  rw [density,outgoing,value_add3,← entries_apply,← entries_apply,hc.1]
  exact congrArg (_ + ·) (hc.2.1 2)

theorem good_flux :
    density b F L o = 1/4 * squareSq (alpha b F) +
      3/2 * vectorSq (beta b F) + 1/2 * vectorSq (betaBar b F) +
      3/2 * (rho b F ^ 2 + sigma b F L o ^ 2) := by
  obtain ⟨he,ha,hd,hA,hD⟩ := (h.entries hb).decomposition
  obtain ⟨hβ,hβ'⟩ := beta_table he h.toPairSkew
  rw [density_eq h hb ho,alpha_table he ha hd,hβ,hβ',rho_eq b h.toPairSkew,
    sigma,rho_eq b (h.dual hb ho).toPairSkew,entries_leftDual hb ho,(h.entries hb).dual_blocks.1]
  exact flux_table ha hd hA hD

theorem contraction_flux :
    contractedSq (entries b F) = 4 * density b F L o := by
  obtain ⟨he,ha,hd,_⟩ := (h.entries hb).decomposition
  rw [density_eq h hb ho]
  exact (congrArg contractedSq he).trans (contracted_table ha hd)

theorem flux_bounds :
    1/4 * good b F L o ≤ density b F L o ∧ density b F L o ≤ 3/2 * good b F L o := by
  have hx : 0 ≤ squareSq (alpha b F) := by unfold squareSq; positivity
  have hy : 0 ≤ vectorSq (beta b F) := by unfold vectorSq; positivity
  have hz : 0 ≤ vectorSq (betaBar b F) := by unfold vectorSq; positivity
  rw [good_flux h hb ho,good]
  constructor <;> linarith only [hx,hy,hz,sq_nonneg (rho b F),sq_nonneg (sigma b F L o)]

theorem determined (k : IsWeyl L G) (ha : alpha b F = alpha b G)
    (hv : beta b F = beta b G) (hw : betaBar b F = betaBar b G)
    (hr : rho b F = rho b G) (hs : sigma b F L o = sigma b G L o) :
    density b F L o = density b G L o := by
  rw [good_flux h hb ho,good_flux k hb ho,ha,hv,hw,hr,hs]

theorem dual_Q : Q L o (leftDual L o F) = Q L o F := by
  rw [Q,Q,mixed,mixed,h.dual_dual hb ho,(cross_neg L _ _).1,(cross_neg L _ _).2,neg_neg,add_comm]

end Curvature.Bel.Null
