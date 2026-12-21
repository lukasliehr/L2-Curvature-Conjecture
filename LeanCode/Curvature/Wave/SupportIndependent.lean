import Curvature.Wave.EnergyCoefficients
import Curvature.Wave.EnergyFamily.Projected
import Curvature.Wave.SupportBound

/-!
# Support-independent Euclidean energy

Lemma 18.25. One order higher is used to form every differentiated
equation in the energy space. The resulting constant sees only the
requested order, the coefficient maximum and the two coercivity bounds.

See `st:a3-linear-wave:support-independent`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Wave

variable {d q : ℕ} {S : System d q} {T lam Λ : ℝ}
open Sobolev
open Multipliers (partialSlot)
open Commuted (partialH1)

private theorem partialH1_norms (m : ℕ) (u : H d q ↑(m+1 : ℕ)) :
    let V := lower (by simp : (m:ℝ) ≤ ↑(m+1:ℕ)) u
    let W := familyNorm (indices d m) (fun α => value (partialH1 m α u))
    W ≤ ‖V‖ ∧ ‖V‖ ≤ Multipliers.D d m * W := by
  intro V W
  have he : W = familyNorm (indices d m) (fun α => partialSlot m α V) := by
    unfold W familyNorm
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun α ha => by
      simp only [Commuted.value_partialH1 ha,V])
  rw [he]
  exact SupportBound.derivative_norms V

namespace System.Bounded

variable (h : S.Bounded T lam Λ) (P : Cutoff) (m : ℕ) (hm : 1 ≤ m)
    {U : ℝ → H d q ↑(m+1 : ℕ)} {V F : ℝ → H d q m}
    (hu : ContinuousOn U (Icc 0 T)) (hv : ContinuousOn V (Icc 0 T))
    (hf : ContinuousOn F (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt
      (fun r => lower (by simp : (m:ℝ) ≤ ↑(m+1:ℕ)) (U r)) (V t) (Icc 0 T) t)
    (he : ∀ t ∈ Icc 0 T, h.solves P m t (U t) (V t) (F t))

include hm hu hv hf hd he

theorem support_bound :
    ∀ t ∈ Icc 0 T, ‖lower (by simp : (m:ℝ) ≤ ↑(m+1:ℕ)) (U t)‖ ≤
      SupportBound.energyConstant d m T lam Λ (S.M T m) *
        (‖lower (by simp : (m:ℝ) ≤ ↑(m+1:ℕ)) (U 0)‖ + ∫ r in (0:ℝ)..T, ‖F r‖) := by
  let W := fun α t => partialH1 m α (U t)
  let Y := fun α t => partialSlot m α (V t)
  let G := fun α t => partialSlot m α (F t) + h.commutator P m t (U t) (V t) α
  have H := projected_energy (indices d m) (u := W) (v := Y) (g := G)
    (P := P.L) (R := P.H 1) (a := h.timeCoeff m) (a' := h.dtCoeff)
    (b := fun j => h.spaceCoeff j m) (b' := h.dxCoeff) (c := h.lowerCoeff m)
    (M := S.M T m) (lam := lam) (Λ := Λ)
    h.time h.dtCoeff_continuous (fun _ ht => h.timeCoeff_derivative m ht)
    (fun t ht x => by rw [h.timeCoeff_apply m ht]; exact h.A₀_sym (t,x) ht)
    (fun t ht j x => by rw [h.spaceCoeff_apply j m ht]; exact h.A_sym j (t,x) ht)
    (fun _ ht => h.spaceCoeff_derivative m ht)
    (fun t ht x => by rw [h.timeCoeff_apply m ht]; exact h.coercive (t,x) ht)
    (fun _ ht => h.dtCoeff_bound hm ht) (fun _ ht => h.dxCoeff_bound hm ht)
    (fun _ ht => h.lowerCoeff_bound m ht) P.selfAdjoint P.L_norm P.value_eq
    (fun α _ => (partialH1 m α).continuous.comp_continuousOn hu)
    (fun α _ => (partialSlot m α).continuous.comp_continuousOn hv)
    (fun _ ha _ ht => Commuted.partialH1_time ha (hd _ ht))
    (fun _ ha _ ht => h.commuted ha (he _ ht))
  exact SupportBound.estimate (d := d) (s := m) (M := S.M T m)
    (U := fun t => ‖lower (by simp : (m:ℝ) ≤ ↑(m+1:ℕ)) (U t)‖)
    (u := fun t => familyNorm (indices d m) (fun α => value (W α t)))
    (G := fun t => familyNorm (indices d m) (fun α => G α t))
    (E := familyEnergy (indices d m) (h.timeCoeff m) W)
    h.time.le h.positive h.order (h.M_nonneg m)
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) (fun _ _ => familyNorm_nonneg _ _)
    hf.norm (fun _ ht => h.commuted_force_bound hm ht (he _ ht))
    (fun t _ => partialH1_norms m (U t)) H

theorem support_sup :
    sSup ((fun t => ‖lower (by simp : (m:ℝ) ≤ ↑(m+1:ℕ)) (U t)‖) '' Icc 0 T) ≤
      SupportBound.energyConstant d m T lam Λ (S.M T m) *
        (‖lower (by simp : (m:ℝ) ≤ ↑(m+1:ℕ)) (U 0)‖ + ∫ r in (0:ℝ)..T, ‖F r‖) := by
  refine csSup_le ((nonempty_Icc.mpr h.time.le).image _) ?_
  rintro _ ⟨t,ht,rfl⟩
  exact h.support_bound P m hm hu hv hf hd he t ht

end System.Bounded
end Curvature.Wave
