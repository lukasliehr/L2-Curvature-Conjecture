import Curvature.FIO.Spectral
import Curvature.ProductSlab.Atoms.Budget

/-!
# Weighted pairs as classes of spectral pairs

For steps 2 and 3 of `st:fd180-2:core`. A pair `h = (h₊,h₋)` with `λh ∈ L²` is a class of measurable
spectral pairs. This realization is complex linear and injective, and `‖λh‖₂` is the spectral weight
of the class. The smooth pairs with compact support away from zero are the elements of the core.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.LowReference.CapCore

open Angular (Space)
open Angular.Frequency (Sign)
open FIO.Spectral (Core Weighted core_ae homogeneous)
open Initial.Inversion (S₀)
open ProductSlab.FixedPhase (radial radial_sum)
open ProductSlab.Impulse (SmoothPair component component_neg component_pos spectralWeight
  sum_sign)
open Strichartz (Coefficients)

section Class

theorem rep_add (u v : Weighted) (i : Fin 2) :
    (u + v).rep i =ᵐ[volume] fun ξ => u.rep i ξ + v.rep i ξ := by
  have h : (u + v).stored i = u.stored i + v.stored i := rfl
  filter_upwards [Lp.coeFn_add (u.stored i) (v.stored i)] with ξ hξ
  rw [Weighted.rep,h,hξ,Pi.add_apply,smul_add]
  rfl

theorem rep_smul (c : ℂ) (u : Weighted) (i : Fin 2) :
    (c • u).rep i =ᵐ[volume] fun ξ => c • u.rep i ξ := by
  have h : (c • u).stored i = c • u.stored i := rfl
  filter_upwards [Lp.coeFn_smul c (u.stored i)] with ξ hξ
  rw [Weighted.rep,h,hξ,Pi.smul_apply,smul_comm]
  rfl

/-- The Borel representative `(h₊,h₋)`. -/
def pairFunction (u : Weighted) (ξ : Space) : ℂ × ℂ := (u.rep 0 ξ,u.rep 1 ξ)

theorem pairFunction_measurable (u : Weighted) : Measurable (pairFunction u) :=
  (u.measurable 0).prodMk (u.measurable 1)

/-- The class of a weighted pair among all measurable spectral pairs. -/
def pairClass : Weighted →ₗ[ℂ] Coefficients where
  toFun u := AEEqFun.mk (pairFunction u) (pairFunction_measurable u).aestronglyMeasurable
  map_add' u v := by
    refine AEEqFun.ext ?_
    filter_upwards [AEEqFun.coeFn_mk (pairFunction (u + v))
      (pairFunction_measurable (u + v)).aestronglyMeasurable,
      AEEqFun.coeFn_mk (pairFunction u) (pairFunction_measurable u).aestronglyMeasurable,
      AEEqFun.coeFn_mk (pairFunction v) (pairFunction_measurable v).aestronglyMeasurable,
      AEEqFun.coeFn_add (AEEqFun.mk (pairFunction u)
        (pairFunction_measurable u).aestronglyMeasurable) (AEEqFun.mk (pairFunction v)
          (pairFunction_measurable v).aestronglyMeasurable),rep_add u v 0,rep_add u v 1]
      with ξ h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁,h₄,Pi.add_apply,h₂,h₃,pairFunction,h₅,h₆]
    rfl
  map_smul' c u := by
    refine AEEqFun.ext ?_
    filter_upwards [AEEqFun.coeFn_mk (pairFunction (c • u))
      (pairFunction_measurable (c • u)).aestronglyMeasurable,
      AEEqFun.coeFn_mk (pairFunction u) (pairFunction_measurable u).aestronglyMeasurable,
      AEEqFun.coeFn_smul c (AEEqFun.mk (pairFunction u)
        (pairFunction_measurable u).aestronglyMeasurable),rep_smul c u 0,rep_smul c u 1]
      with ξ h₁ h₂ h₃ h₄ h₅
    rw [h₁,RingHom.id_apply,h₃,Pi.smul_apply,h₂,pairFunction,h₄,h₅]
    rfl

theorem pairClass_ae (u : Weighted) : pairClass u =ᵐ[volume] pairFunction u :=
  AEEqFun.coeFn_mk _ _

theorem pairClass_injective : Function.Injective pairClass := by
  intro u v h
  have h₁ : pairFunction u =ᵐ[volume] pairFunction v :=
    (pairClass_ae u).symm.trans (h ▸ pairClass_ae v)
  refine Weighted.ext fun i => ?_
  fin_cases i
  · exact h₁.mono fun ξ hξ => congrArg Prod.fst hξ
  · exact h₁.mono fun ξ hξ => congrArg Prod.snd hξ

/-- `‖λh‖₂` is the spectral weight of the class. -/
theorem pairClass_weight (u : Weighted) :
    ENNReal.ofReal ‖u‖ = spectralWeight (pairClass u) := by
  have hr (i : Fin 2) (ε : Sign) (h : ∀ ξ, component (pairFunction u ξ) ε = u.rep i ξ) :
      eLpNorm (radial (pairClass u) ε) 2 volume =
        eLpNorm (fun ξ => ‖ξ‖ • u.rep i ξ) 2 volume := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [pairClass_ae u] with ξ hξ
    rw [radial,hξ,h,Complex.real_smul]
  refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  rw [← radial_sum,sum_sign,hr 0 _ fun ξ => component_pos _,hr 1 _ fun ξ => component_neg _,
    ← ENNReal.ofReal_pow (norm_nonneg _),u.value_norm,Fin.sum_univ_two,
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (u.mem 0).2.ne,
    ENNReal.ofReal_toReal (u.mem 1).2.ne]

end Class

section Smooth

/-- An element of the core as a function with values in pairs. -/
def corePair (u : Core) (ξ : Space) : ℂ × ℂ := ((u 0).val ξ,(u 1).val ξ)

theorem corePair_smooth (u : Core) : SmoothPair (corePair u) := by
  obtain ⟨h₁,k₁,a₁⟩ := (u 0).property
  obtain ⟨h₂,k₂,a₂⟩ := (u 1).property
  have hs : tsupport (corePair u) ⊆ tsupport (u 0).val ∪ tsupport (u 1).val := by
    refine closure_minimal (fun ξ hξ => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
    by_contra hn
    rw [mem_union,not_or] at hn
    have e₁ : (u 0).val ξ = 0 := image_eq_zero_of_notMem_tsupport hn.1
    have e₂ : (u 1).val ξ = 0 := image_eq_zero_of_notMem_tsupport hn.2
    exact hξ (Prod.ext e₁ e₂)
  exact ⟨h₁.prodMk h₂,(k₁.isCompact.union k₂.isCompact).of_isClosed_subset (isClosed_tsupport _) hs,
    fun h => (hs h).elim a₁ a₂⟩

variable {f : Space → ℂ × ℂ} (hf : SmoothPair f)

theorem entry_core {L : ℂ × ℂ → ℂ} (hL : ContDiff ℝ ∞ L) (h₀ : L 0 = 0)
    (hf : SmoothPair f) : (fun ξ => L (f ξ)) ∈ S₀ :=
  ⟨hL.comp hf.smooth,hf.compact.comp_left (g := L) h₀,
    fun h => hf.away (closure_mono (Function.support_comp_subset h₀ f) h)⟩

/-- A smooth annular pair as an element of the core. -/
def smoothCore (hf : SmoothPair f) : Core :=
  ![⟨fun ξ => (f ξ).1,entry_core contDiff_fst rfl hf⟩,
    ⟨fun ξ => (f ξ).2,entry_core contDiff_snd rfl hf⟩]

theorem corePair_core : corePair (smoothCore hf) = f := rfl

/-- The class of an element of the core. -/
theorem homogeneous_class (u : Core) : pairClass (homogeneous u) =ᵐ[volume] corePair u := by
  filter_upwards [pairClass_ae (homogeneous u),core_ae u 0,core_ae u 1] with ξ h₁ h₂ h₃
  rw [h₁,pairFunction,h₂,h₃]
  rfl

include hf in
/-- A weighted pair whose class is a smooth annular pair is the corresponding core element. -/
theorem homogeneous_of_class {u : Weighted} (h : pairClass u =ᵐ[volume] f) :
    u = homogeneous (smoothCore hf) :=
  pairClass_injective (AEEqFun.ext (h.trans (homogeneous_class (smoothCore hf)).symm))

end Smooth

end Curvature.LowReference.CapCore
