import Curvature.Registration.Prefix.Commute.Vacuum

/-!
# The two cancellations in the traced Ricci action

For `jet:commute`, a trace on the new variable of a differentiated
curvature is a divergence. The contribution from acting on the paired
derivative is a Ricci trace. Both vanish in vacuum.
-/

open Matrix
noncomputable section

namespace Curvature.Registration.Prefix.Commute

variable {G : Metric} {X : Jet}

/-- Exchange the two independent pairs, preserving the order within each. -/
theorem sum_pairs {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private theorem contracted_zero (G : Metric) (F : Slot → Slot → Slot → ℝ) (Y : Slot → ℝ)
    (h : ∀ r, (∑ μ, ∑ ν, G μ ν * F μ ν r) = 0) :
    (∑ μ, ∑ ν, G μ ν * ∑ l, ∑ r, G l r * F μ ν r * Y l) = 0 := by
  simp only [Finset.mul_sum]
  rw [sum_pairs]
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun r _ => ?_
  calc
    _ = (G l r * Y l) * (∑ μ, ∑ ν, G μ ν * F μ ν r) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [h r,mul_zero]

def mainTerm (G : Metric) (X Y : Jet) (b : Slot) (l : Word) :=
  ∑ μ, ∑ ν, G μ ν * action G X (pre [ν] Y) μ b l

variable (h : Vacuum G X)
include h

theorem Vacuum.head_zero (Y : Jet) (b : Slot) (l : Word) :
    (∑ μ, ∑ ν, G μ ν * ∑ k, ∑ r, G k r * X [μ,b,ν,r] * Y (k::l)) = 0 :=
  contracted_zero G (fun μ ν r => X [μ,b,ν,r]) (fun k => Y (k::l)) (h.ricci [] b)

theorem Vacuum.trace_action (Y : Jet) (b : Slot) (l : Word) :
    (∑ μ, ∑ ν, G μ ν * action G X Y μ b (ν::l)) = mainTerm G X Y b l := by
  have he (μ ν) : action G X Y μ b (ν::l) =
      (∑ k, ∑ r, G k r * X [μ,b,ν,r] * Y (k::l)) + action G X (pre [ν] Y) μ b l := by
    unfold action
    conv_lhs => erw [Fin.sum_univ_succ]
    rfl
  simp only [he,mul_add,Finset.sum_add_distrib,h.head_zero,zero_add]
  rfl

theorem Vacuum.differentiated_zero (Y : Jet) (b : Slot) (l : Word) :
    (∑ μ, ∑ ν, G μ ν * action G (pre [μ] X) Y ν b l) = 0 := by
  have he (t : Fin l.length) :=
    contracted_zero G (fun a c r => X [a,c,b,l.get t,r]) (fun k => Y (l.set t.val k))
      (h.divergence [] b (l.get t))
  unfold action
  conv_lhs =>
    arg 2; ext μ
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  simpa only [Finset.mul_sum] using! he i

theorem Vacuum.combined (b : Slot) (l : Word) :
    (∑ μ, ∑ ν, G μ ν * (action G (pre [μ] X) X ν b l + action G X (pre [μ] X) ν b l +
      action G X X μ b (ν::l))) = crossed G X X b l := by
  have he : (∑ μ, ∑ ν, G μ ν * action G X (pre [μ] X) ν b l) = mainTerm G X X b l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by
      rw [h.symmetric.apply μ ν]
  simp only [mul_add,Finset.sum_add_distrib,h.differentiated_zero,he,h.trace_action,zero_add]
  rw [← two_mul]
  rfl

end Curvature.Registration.Prefix.Commute
