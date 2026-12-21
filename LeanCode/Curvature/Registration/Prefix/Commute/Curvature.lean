import Curvature.Registration.Prefix.Commute.TraceAction

/-!
# The wave operator on the uncommuted curvature

For `jet:commute`, tracing the cyclic derivative gives two Ricci
actions. The first free curvature slot gives minus the B contraction;
the last two give twice the alternating M contraction.
-/

open Matrix
noncomputable section

namespace Curvature.Registration.Prefix.Commute

open WeylArray (metricB metricM metricP metricSymP)

variable {G : Metric} {X : Jet}

private def fold (G : Metric) (F : Slot → Slot → Slot → Slot → ℝ) :=
  ∑ μ, ∑ ν, G μ ν * ∑ l, ∑ r, G l r * F μ ν l r

private theorem reorder (G : Metric) (F : Slot → Slot → Slot → Slot → ℝ) :
    fold G F = ∑ μ, ∑ r, ∑ ν, ∑ l, G μ ν * G l r * F μ ν l r := by
  unfold fold
  simp only [Finset.mul_sum,mul_assoc]
  refine Finset.sum_congr rfl fun μ _ => ?_
  conv_lhs =>
    arg 2; ext ν
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private def H (G : Metric) (X : Jet) (a b c d : Slot) :=
  fold G fun μ ν l r => X [μ,a,b,r] * X [ν,l,c,d]

private theorem M_eq (G : Metric) (X : Jet) (a b c d : Slot) :
    metricM G (block X []) (block X []) a b c d =
      fold G (fun μ ν l r => X [μ,a,c,r] * X [ν,b,l,d]) := by
  rw [reorder]
  simp only [metricM,block,List.nil_append,mul_assoc]

variable (h : Vacuum G X)
include h

private theorem M_exchange (a b c d : Slot) :
    metricM G (block X []) (block X []) b a c d =
      metricM G (block X []) (block X []) a b d c := by
  rw [M_eq,M_eq,fold,fold,Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [h.symmetric.apply μ ν,Finset.sum_comm]
  refine congrArg (G μ ν * ·) (Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun r _ => ?_)
  have ha : X [μ,a,r,d] = -X [μ,a,d,r] := (h.pairs []).second μ a r d
  have hb : X [ν,b,c,l] = -X [ν,b,l,c] := (h.pairs []).second ν b c l
  rw [h.symmetric.apply l r,ha,hb]
  ring

private theorem H_difference (a b c d : Slot) :
    H G X a b c d - H G X b a c d = -metricB G (block X []) (block X []) a b c d := by
  have he (μ r : Slot) : X [μ,a,b,r] - X [μ,b,a,r] = -X [μ,r,a,b] := by
    have hc := h.cycle [] μ a b r
    rw [(h.pairs []).first b μ,(h.pairs []).exchange a b] at hc
    exact eq_neg_of_add_eq_zero_left (by
      change block X [] μ a b r - block X [] μ b a r + block X [] μ r a b = 0
      linarith only [hc])
  rw [H,H,reorder,reorder]
  simp only [metricB,block,List.nil_append,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun l _ => ?_
  rw [h.symmetric.apply l r]
  linear_combination G μ ν * G l r * X [ν,l,c,d] * he μ r

private theorem main_three (a b c d : Slot) :
    mainTerm G X X a [b,c,d] = H G X a b c d +
      metricM G (block X []) (block X []) a b c d -
        metricM G (block X []) (block X []) a b d c := by
  rw [H,M_eq,M_eq]
  unfold mainTerm fold
  simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [← mul_add,← mul_sub]
  apply congrArg (G μ ν * ·)
  erw [action,Fin.sum_univ_three]
  simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
  change G l r * X [μ,a,b,r] * X [ν,l,c,d] +
      G l r * X [μ,a,c,r] * X [ν,b,l,d] +
      G l r * X [μ,a,d,r] * X [ν,b,c,l] = _
  have hs : X [ν,b,c,l] = -X [ν,b,l,c] := (h.pairs []).second ν b c l
  rw [hs]
  ring

theorem Vacuum.curvature_wave (a b c d : Slot)
    (hs : ∀ μ i ν j, X [μ,i,ν,j,c,d] - X [i,μ,ν,j,c,d] = action G X X μ i [ν,j,c,d]) :
    trace G X [a,b,c,d] = metricSymP G (block X []) (block X []) a b c d := by
  have h₀ (i j) : (∑ μ, ∑ ν, G μ ν * X [i,μ,ν,j,c,d]) = 0 :=
    h.divergence [i] j c d
  have he : trace G X [a,b,c,d] =
      ((∑ μ, ∑ ν, G μ ν * action G X X μ a [ν,b,c,d]) + (∑ μ, ∑ ν, G μ ν * X [a,μ,ν,b,c,d])) -
      ((∑ μ, ∑ ν, G μ ν * action G X X μ b [ν,a,c,d]) + (∑ μ, ∑ ν, G μ ν * X [b,μ,ν,a,c,d])) := by
    simp only [trace,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    have hc : X [μ,ν,a,b,c,d] = X [μ,a,ν,b,c,d] - X [μ,b,ν,a,c,d] :=
      h.differential [μ] ν a b c d
    rw [hc,← hs,← hs]
    ring
  rw [he,h₀,h₀,add_zero,add_zero,h.trace_action X a [b,c,d],h.trace_action X b [a,c,d],
    main_three h,main_three h,M_exchange h a b c d,M_exchange h a b d c,metricSymP,metricP]
  linarith only [H_difference h a b c d]

end Curvature.Registration.Prefix.Commute
