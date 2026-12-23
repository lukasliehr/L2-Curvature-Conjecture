import Curvature.Analysis.Elementary.Norms
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Background for the slice and window estimates

Remark `st:coulomb-restart:smooth-family:background`, items (4) and (12). These are library
facts: the algebra of bounded endomorphisms, the fixed point of a contraction, the
fundamental theorem with right derivatives, Tonelli's theorem for s-finite measures and the
norm of a Bochner integral. The finite-exponent Hölder inequality is in `FiniteBochner`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section

namespace Curvature.Coulomb.Background

section Four

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The bounded endomorphisms are complete, and the norm is submultiplicative. -/
theorem endomorphisms [CompleteSpace E] : CompleteSpace (E →L[ℝ] E) ∧
    (∀ A B : E →L[ℝ] E, A * B = A.comp B) ∧ (∀ A B : E →L[ℝ] E, ‖A * B‖ ≤ ‖A‖ * ‖B‖) ∧
    ‖(1 : E →L[ℝ] E)‖ ≤ 1 :=
  ⟨inferInstance,fun _ _ => rfl,fun A B => A.opNorm_comp_le B,ContinuousLinearMap.norm_id_le⟩

/-- The library fixed point of a contraction of a nonempty complete metric space. -/
theorem fixed_point {M : Type*} [MetricSpace M] [CompleteSpace M] [Nonempty M] {K : ℝ≥0}
    {f : M → M} (hK : K < 1) (hf : LipschitzWith K f) :
    f (ContractingWith.fixedPoint f ⟨hK,hf⟩) = ContractingWith.fixedPoint f ⟨hK,hf⟩ :=
  ContractingWith.fixedPoint_isFixedPt ⟨hK,hf⟩

variable [CompleteSpace E] {a b : ℝ}

/-- The increment from an integrable right derivative. -/
theorem increment_right (hab : a ≤ b) {U V : ℝ → E} (hU : ContinuousOn U (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivWithinAt U (V s) (Ioi s) s)
    (hV : IntervalIntegrable V volume a b) : U b - U a = ∫ s in a..b, V s :=
  (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hU hd hV).symm

/-- The case of a continuous extension of the interior derivative. -/
theorem increment (hab : a ≤ b) {U V : ℝ → E} (hU : ContinuousOn U (Icc a b))
    (hV : ContinuousOn V (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt U (V s) s) :
    IntervalIntegrable V volume a b ∧ U b - U a = ∫ s in a..b, V s :=
  have hi := hV.intervalIntegrable_of_Icc hab
  ⟨hi,increment_right hab hU (fun s hs => (hd s hs).hasDerivWithinAt) hi⟩

/-- Curves given only on the closed interval are extended by their endpoint values. -/
theorem increment_extend (hab : a ≤ b) (U V : C(Icc a b, E))
    (hd : ∀ s (hs : s ∈ Ioo a b), HasDerivWithinAt (IccExtend hab U) (V ⟨s,Ioo_subset_Icc_self hs⟩)
      (Ioo a b) s) :
    U ⟨b,right_mem_Icc.mpr hab⟩ - U ⟨a,left_mem_Icc.mpr hab⟩ = ∫ s in a..b, IccExtend hab V s := by
  have h := (increment hab (U := IccExtend hab U) (V := IccExtend hab V)
    U.continuous.Icc_extend'.continuousOn V.continuous.Icc_extend'.continuousOn fun s hs => by
      rw [IccExtend_of_mem hab V (Ioo_subset_Icc_self hs)]
      exact (hd s hs).hasDerivAt (Ioo_mem_nhds hs.1 hs.2)).2
  rwa [IccExtend_right,IccExtend_left] at h

omit [CompleteSpace E] in
theorem increment_self (U V : ℝ → E) : U a - U a = 0 ∧ ∫ s in a..a, V s = 0 :=
  ⟨sub_self _,intervalIntegral.integral_same⟩

end Four

section Twelve

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- The s-finite measures are the countable sums of finite measures. -/
theorem sFinite_iff : SFinite μ ↔
    ∃ m : ℕ → Measure X, (∀ n, IsFiniteMeasure (m n)) ∧ μ = Measure.sum m :=
  ⟨fun h => h.out',fun h => ⟨h⟩⟩

theorem sFinite_of_sigmaFinite [SigmaFinite μ] : SFinite μ := inferInstance

/-- Tonelli's theorem for a.e. measurable functions with values in `[0,∞]`. -/
theorem tonelli [SFinite μ] [SFinite ν] {h : X × Y → ℝ≥0∞} (hh : AEMeasurable h (μ.prod ν)) :
    ∫⁻ x, ∫⁻ y, h (x,y) ∂ν ∂μ = ∫⁻ y, ∫⁻ x, h (x,y) ∂μ ∂ν :=
  lintegral_lintegral_swap (f := fun x y => h (x,y)) hh

/-- The version for a nonnegative real integrand, through its image in `[0,∞]`. -/
theorem tonelli_real [SFinite μ] [SFinite ν] {h : X × Y → ℝ} (hh : AEMeasurable h (μ.prod ν)) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (h (x,y)) ∂ν ∂μ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (h (x,y)) ∂μ ∂ν :=
  tonelli hh.ennreal_ofReal

theorem integral_toReal {f : X → ℝ} (h₀ : 0 ≤ᵐ[μ] f) (hf : AEStronglyMeasurable f μ) :
    ∫ x, f x ∂μ = (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal :=
  integral_eq_lintegral_of_nonneg_ae h₀ hf

theorem norm_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X → E) :
    ‖∫ x, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm f

end Twelve

end Curvature.Coulomb.Background
