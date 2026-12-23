import Curvature.LowReference.LabelTransport.Fields
import Curvature.ProductSlab.CapSeries.Labels

/-!
# The labels of the wave theorem on the unit interval

For Lemma `st:fd180-6:transport`. The families of `st:a25-short-atoms:wave` on a closed interval
`I = [a,b]` are indexed by `{±1} ⊔ ({±1} × [a,b])` with counting measure on the points and Lebesgue
measure on the intervals. For `I = [0,1]` this is the label space of Definition
`st:fd180-6:labels`: a measurable equivalence preserves the measures, the signs and the births.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.LowReference.LabelTransport

open Optical.NormalData (minus plus)
open ProductSlab (Window)
open ProductSlab.FixedPhase (capBirth capLabels capSign)
open ProductSlab.Impulse (sum_sign)
open Registration.Prefix (Labels.Γ Labels.branch Labels.lintegral Labels.sign Labels.tagged
  Labels.time Labels.ν)

/-- The two signs, with `+1` first -/
def signEquiv : Fin 2 ≃ Strategy.Sign where
  toFun := ![plus,minus]
  invFun σ := if σ.val = 1 then 0 else 1
  left_inv i := by
    fin_cases i
    · exact if_pos rfl
    · exact if_neg (by change ¬(-1:ℝ) = 1; norm_num)
  right_inv σ := by
    change ![plus,minus] (if σ.val = 1 then 0 else 1) = σ
    rcases σ.property with h | h
    · rw [if_neg (by rw [h]; norm_num)]
      exact Subtype.ext h.symm
    · rw [if_pos h]
      exact Subtype.ext h.symm

variable (I : Window 1) (ha : I.a = 0) (hb : I.b = 1)

/-- The labels `{±1} ⊔ ({±1} × [0,1])` in the two notations -/
def toCap : Labels.Γ ≃ᵐ (capLabels I).Γ where
  toFun := Sum.elim (fun i => .inl (signEquiv i)) fun z =>
    .inr ⟨signEquiv z.1,z.2.val,by
      change z.2.val ∈ Icc I.a I.b
      rw [ha,hb]
      exact z.2.property⟩
  invFun := Sum.elim (fun σ => .inl (signEquiv.symm σ)) fun q =>
    .inr (signEquiv.symm q.1,⟨q.2.val,by
      have h : q.2.val ∈ Icc I.a I.b := q.2.property
      rwa [ha,hb] at h⟩)
  left_inv := by
    rintro (i | ⟨i,s⟩)
    · exact congrArg Sum.inl (signEquiv.symm_apply_apply i)
    · exact congrArg Sum.inr (Prod.ext (signEquiv.symm_apply_apply i) rfl)
  right_inv := by
    rintro (σ | ⟨σ,s⟩)
    · exact congrArg Sum.inl (signEquiv.apply_symm_apply σ)
    · refine congrArg Sum.inr ?_
      exact Sigma.ext (signEquiv.apply_symm_apply σ) HEq.rfl
  measurable_toFun := by
    refine measurable_fun_sum (measurable_of_finite _) ?_
    refine (measurable_from_prod_countable_right fun i => ?_)
    exact ((capLabels I).measurable_tagged (signEquiv i)).comp
      (measurable_subtype_coe.subtype_mk)
  measurable_invFun := by
    refine (capLabels I).measurable_iff.mpr fun σ => ?_
    have h : Measurable fun x : (capLabels I).interval σ => (⟨x.val,by
        have h : x.val ∈ Icc I.a I.b := x.property
        rwa [ha,hb] at h⟩ : unitInterval) := measurable_subtype_coe.subtype_mk
    exact measurable_inr.comp ((measurable_const (a := signEquiv.symm σ)).prodMk h)

theorem toCap_point (i : Fin 2) : toCap I ha hb (.inl i) = .inl (signEquiv i) := rfl

theorem toCap_sign (γ : Labels.Γ) : capSign I (toCap I ha hb γ) = signOf γ := by
  have key (i : Fin 2) : signEquiv i =
      (⟨if i = 0 then 1 else -1,by split_ifs <;> simp⟩ : Strategy.Sign) := by
    fin_cases i <;> exact Subtype.ext (by simp [signEquiv,plus,minus])
  rcases γ with i | ⟨i,s⟩
  · exact (key i).trans (Subtype.ext rfl)
  · exact (key i).trans (Subtype.ext rfl)

theorem toCap_birth (γ : Labels.Γ) : capBirth I (toCap I ha hb γ) = (Labels.time γ).val := by
  rcases γ with i | ⟨i,s⟩
  · exact ha
  · rfl

theorem toCap_preserving : MeasurePreserving (toCap I ha hb) Labels.ν (capLabels I).ν := by
  obtain ⟨x,y,hl,hs⟩ := I
  obtain rfl : x = 0 := ha
  obtain rfl : y = 1 := hb
  refine ⟨(toCap _ rfl rfl).measurable,Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF (toCap _ rfl rfl).measurable,Labels.lintegral,(capLabels _).lintegral_eq hF]
  have hs (f : Strategy.Sign → ℝ≥0∞) : ∑' σ, f σ = f plus + f minus :=
    (tsum_fintype _).trans (sum_sign f)
  refine (Fin.sum_univ_two _).trans (Eq.trans ?_ (congrArg₂ (· + ·) (hs _) (hs _)).symm)
  exact add_add_add_comm _ _ _ _

end Curvature.LowReference.LabelTransport
