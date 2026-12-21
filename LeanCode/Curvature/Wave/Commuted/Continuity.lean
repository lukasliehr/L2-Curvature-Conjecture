import Curvature.Wave.Commuted.Equation

/-!
# Continuity of commuted forcing terms

For `st:a3-linear-wave:support-independent`, each spatial derivative
of a coefficient is continuous in the supremum topology. Multiplication
and the bounded derivative maps therefore give continuity in L² of every
term before summation, including at the endpoints.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Wave.Commuted
open Sobolev Mixed
open Multipliers (Field coefficient mulH partialSlot partialSlot_bound partialSlot_weak)

variable {d q m : ℕ} {α β : MultiIndex d}

theorem coefficient_continuous (β : MultiIndex d) :
    Continuous (fun A : Field d m q => coefficient A β) := by
  by_cases hb : β ∈ indices d m
  · simp only [Multipliers.coefficient,dif_pos hb]
    exact (smoothBounded.read ⟨β,hb⟩).continuous
  · simp only [Multipliers.coefficient,dif_neg hb]
    exact continuous_const

variable {I : Set ℝ} (P : Cutoff) {A₀ : ℝ → Field d m q}
    {A : Fin d → ℝ → Field d m q} {B : ℝ → Field d m q}
    {U : ℝ → H d q ↑(m+1:ℕ)} {V F : ℝ → H d q m}

private theorem product_continuous (α β : MultiIndex d) (hA : ContinuousOn A₀ I)
    (hV : ContinuousOn V I) :
    ContinuousOn (fun t => multiply (coefficient (A₀ t) β) (partialSlot m α (V t))) I :=
  (multiply.continuous.comp_continuousOn
    ((coefficient_continuous β).comp_continuousOn hA)).clm_apply
      ((partialSlot m α).continuous.comp_continuousOn hV)

theorem term_continuous (h₀ : ContinuousOn A₀ I) (hA : ∀ j, ContinuousOn (A j) I)
    (hB : ContinuousOn B I) (hU : ContinuousOn U I) (hV : ContinuousOn V I)
    (α β : MultiIndex d) :
    ContinuousOn (fun t => term P m (A₀ t) (fun j => A j t) (B t) (U t) (V t) α β) I := by
  have hc := (P.H ↑(m+1:ℕ)).continuous.comp_continuousOn hU
  have hh (j : Fin d) := product_continuous (α-β) β (hA j)
    ((spatialPartial m j).continuous.comp_continuousOn hc)
  have he := product_continuous (α-β) β hB
    ((lower (by simp : (m:ℝ) ≤ ↑(m+1:ℕ))).continuous.comp_continuousOn hc)
  exact (product_continuous (α-β) β h₀ hV).add (P.L.continuous.comp_continuousOn
    ((continuousOn_finsetSum Finset.univ (fun j _ => hh j)).add he))

theorem remainder_continuous (h₀ : ContinuousOn A₀ I) (hA : ∀ j, ContinuousOn (A j) I)
    (hB : ContinuousOn B I) (hU : ContinuousOn U I) (hV : ContinuousOn V I)
    (α : MultiIndex d) :
    ContinuousOn (fun t => remainder P m (A₀ t) (fun j => A j t) (B t) (U t) (V t) α) I :=
  (continuousOn_finsetSum ((subindices α).erase 0) fun β _ =>
    (term_continuous P h₀ hA hB hU hV α β).const_smul (binomial α β : ℝ)).neg

theorem forcing_continuous (h₀ : ContinuousOn A₀ I) (hA : ∀ j, ContinuousOn (A j) I)
    (hB : ContinuousOn B I) (hU : ContinuousOn U I) (hV : ContinuousOn V I) (hF : ContinuousOn F I)
    (α : MultiIndex d) :
    ContinuousOn (fun t => partialSlot m α (F t) +
      remainder P m (A₀ t) (fun j => A j t) (B t) (U t) (V t) α) I :=
  ((partialSlot m α).continuous.comp_continuousOn hF).add
    (remainder_continuous P h₀ hA hB hU hV α)

end Curvature.Wave.Commuted
