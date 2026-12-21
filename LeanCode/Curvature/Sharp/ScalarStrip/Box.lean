import Curvature.Sharp.ScalarStrip.Data
import Curvature.Measure.Holder

/-!
# Scalar Sobolev estimate on a finite box

Use the same nonnegative majorant in all three coordinate directions.
The three marginal integrals contribute one power of its integral.
The Hilbert inequality cancels precisely three powers of the sixth
norm, after checking the possibility of a zero norm.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.Sharp.ScalarStrip
open Sobolev.Grid (Triple)

private theorem power {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {h : Y → ℝ}
    (m : ℕ) (hm : 0 < m) (p : ℝ≥0∞) :
    eLpNorm (fun x => ‖h x‖ ^ m) p μ = eLpNorm h (p*m) μ ^ m := by
  simpa only [Real.rpow_natCast,ENNReal.rpow_natCast,ENNReal.ofReal_natCast] using
    eLpNorm_norm_rpow (p := p) (μ := μ) h (Nat.cast_pos.mpr hm)

theorem estimate {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {h Z : Y → ℝ}
    (hm : MemLp h 6 μ) (hc : AEStronglyMeasurable Z μ)
    (hb : eLpNorm (fun x => h x ^ 4) (3/2) μ ≤
      ∫⁻ x, ‖h x ^ 3 * (h x + 4*Z x)‖ₑ ∂μ) :
    eLpNorm h 6 μ ≤ eLpNorm h 2 μ + 4 * eLpNorm Z 2 μ := by
  have he : eLpNorm (fun x => h x ^ 4) (3/2) μ = eLpNorm h 6 μ ^ 4 := by
    refine (eLpNorm_congr_norm_ae (f := fun x => h x ^ 4) (g := fun x => ‖h x‖ ^ 4)
      (.of_forall fun x => by rw [norm_pow,Real.norm_of_nonneg (by positivity : 0 ≤ ‖h x‖ ^ 4)])).trans ?_
    rw [power _ (by decide),Nat.cast_ofNat,show (4:ℝ≥0∞) = 2*2 by norm_num,
      ← mul_assoc,ENNReal.div_mul_cancel (by norm_num) (by finiteness)]
    norm_num
  have ha : eLpNorm (fun x => ‖h x‖ ^ 3) 2 μ = eLpNorm h 6 μ ^ 3 := by
    rw [power _ (by decide)]
    norm_num
  have hu := eLpNorm_add_le hm.1 (hc.const_smul (4:ℝ)) (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [eLpNorm_const_smul,Real.enorm_of_nonneg (by norm_num),ENNReal.ofReal_ofNat] at hu
  have hv := eLpNorm_le_mul_of_ae_le_mul (p := 2) (q := 2) (r := 1)
    (f := fun x => ‖h x‖ ^ 3) (g := h + (4:ℝ) • Z) (h := fun x => h x ^ 3 * (h x + 4*Z x))
    (hm.1.norm.pow 3) (hm.1.add (hc.const_smul _)) zero_le_one
    (.of_forall fun x => by
      rw [norm_mul,norm_pow,Real.norm_of_nonneg (by positivity : 0 ≤ ‖h x‖^3),one_mul]
      exact le_rfl)
  rw [ha,ENNReal.ofReal_one,one_mul] at hv
  rw [he,← eLpNorm_one_eq_lintegral_enorm] at hb
  by_cases hz : eLpNorm h 6 μ = 0
  · rw [hz]; exact zero_le
  apply (ENNReal.mul_le_mul_iff_right (pow_ne_zero 3 hz) (ENNReal.pow_ne_top hm.2.ne)).mp
  rw [← pow_succ]
  exact hb.trans (hv.trans (mul_le_mul_right hu _))

def basis : Fin 3 → Triple := ![(1,0,0),(0,1,0),(0,0,1)]

structure Box where
  l : ℝ
  r : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  first : 1 ≤ r-l
  second : 1 ≤ b-a
  third : 1 ≤ d-c

namespace Box
variable (B : Box)

def carrier := Icc B.l B.r ×ˢ (Icc B.a B.b ×ˢ Icc B.c B.d)
def inside := Ioo B.l B.r ×ˢ (Ioo B.a B.b ×ˢ Ioo B.c B.d)

theorem compact : IsCompact B.carrier :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem interior_eq : interior B.carrier = B.inside := by
  simp only [inside,carrier,interior_prod_eq,interior_Icc]

def μ : Measure Triple := (volume.restrict (Icc B.l B.r)).prod
  ((volume.restrict (Icc B.a B.b)).prod (volume.restrict (Icc B.c B.d)))

theorem measure : B.μ = volume.restrict B.carrier := by
  rw [μ,Measure.prod_restrict,Measure.prod_restrict]
  rfl

theorem interior_ae : ∀ᵐ x ∂B.μ, x ∈ B.inside := by
  rw [μ,← restrict_Ioo_eq_restrict_Icc,← restrict_Ioo_eq_restrict_Icc (a := B.a),
    ← restrict_Ioo_eq_restrict_Icc (a := B.c),Measure.prod_restrict,Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))

variable {B} {h Z : Triple → ℝ}

theorem marginal (H : Data B.carrier basis h Z) :
    eLpNorm (fun q => h q ^ 4) (3/2) B.μ ≤
      ∫⁻ q, ‖h q ^ 3 * (h q + 4 * Z q)‖ₑ ∂B.μ := by
  classical
  let f := fun q => h q ^ 3 * (h q + 4 * Z q)
  have hc : ContinuousOn f B.carrier :=
    (H.continuous.pow 3).mul (H.continuous.add (continuousOn_const.mul H.control))
  let a := fun q => ‖B.carrier.indicator f q‖ₑ
  have hm : Measurable a := (hc.measurable_piecewise continuousOn_const B.compact.measurableSet).enorm
  have he : ∀ q ∈ B.carrier, a q = ‖f q‖ₑ := fun _ hq =>
    congrArg (‖·‖ₑ) (indicator_of_mem hq f)
  have ht : ∫⁻ q, a q ∂B.μ = ∫⁻ q, ‖f q‖ₑ ∂B.μ := by
    rw [B.measure]
    exact lintegral_congr_ae ((ae_restrict_mem B.compact.measurableSet).mono he)
  have hh := Sobolev.Grid.marginal_bound (volume.restrict (Icc B.l B.r))
    (volume.restrict (Icc B.a B.b)) (volume.restrict (Icc B.c B.d))
    (v := fun q => h q ^ 4) (p := fun _ => 0) hm hm hm measurable_const
  refine le_trans (hh ?_) ?_
  · filter_upwards [B.interior_ae] with q hq
    rcases q with ⟨x,y,z⟩
    obtain ⟨hx,hy,hz⟩ := hq
    simp only [zero_add]
    refine ⟨?_,?_,?_⟩
    · have h₀ : MapsTo (fun t => (t,y,z)) (Icc B.l B.r) B.carrier :=
        fun _ h => ⟨h,Ioo_subset_Icc_self hy,Ioo_subset_Icc_self hz⟩
      have h₁ : MapsTo (fun t => (t,y,z)) (Ioo B.l B.r) (interior B.carrier) := by
        rw [B.interior_eq]
        exact fun _ h => ⟨h,hy,hz⟩
      exact (H.fourth (l := fun t => (t,y,z)) 0 (fun t => (hasDerivAt_id' t).prodMk
        (hasDerivAt_const t (y,z))) h₀ h₁ B.first (Ioo_subset_Icc_self hx)).trans_eq
        (setLIntegral_congr_fun measurableSet_Icc fun _ h => (he _ (h₀ h)).symm)
    · have h₀ : MapsTo (fun t => (x,t,z)) (Icc B.a B.b) B.carrier :=
        fun _ h => ⟨Ioo_subset_Icc_self hx,h,Ioo_subset_Icc_self hz⟩
      have h₁ : MapsTo (fun t => (x,t,z)) (Ioo B.a B.b) (interior B.carrier) := by
        rw [B.interior_eq]
        exact fun _ h => ⟨hx,h,hz⟩
      exact (H.fourth (l := fun t => (x,t,z)) 1 (fun t => (hasDerivAt_const t x).prodMk
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))) h₀ h₁ B.second (Ioo_subset_Icc_self hy)).trans_eq
        (setLIntegral_congr_fun measurableSet_Icc fun _ h => (he _ (h₀ h)).symm)
    · have h₀ : MapsTo (fun t => (x,y,t)) (Icc B.c B.d) B.carrier :=
        fun _ h => ⟨Ioo_subset_Icc_self hx,Ioo_subset_Icc_self hy,h⟩
      have h₁ : MapsTo (fun t => (x,y,t)) (Ioo B.c B.d) (interior B.carrier) := by
        rw [B.interior_eq]
        exact fun _ h => ⟨hx,hy,h⟩
      exact (H.fourth (l := fun t => (x,y,t)) 2 (fun t => (hasDerivAt_const t x).prodMk
        ((hasDerivAt_const t y).prodMk (hasDerivAt_id' t))) h₀ h₁ B.third (Ioo_subset_Icc_self hz)).trans_eq
        (setLIntegral_congr_fun measurableSet_Icc fun _ h => (he _ (h₀ h)).symm)
  · rw [lintegral_zero]
    change ((0 + (∫⁻ q, a q ∂B.μ)) * (∫⁻ q, a q ∂B.μ) * (∫⁻ q, a q ∂B.μ)) ^
      (1/3:ℝ) ≤ _
    rw [zero_add,ht,mul_assoc,← pow_three,show (1/3:ℝ) = (↑(3:ℕ):ℝ)⁻¹ by norm_num,
      ENNReal.pow_rpow_inv_natCast (by decide)]

theorem six (H : Data B.carrier basis h Z) :
    eLpNorm h 6 (volume.restrict B.carrier) ≤
      eLpNorm h 2 (volume.restrict B.carrier) + 4 * eLpNorm Z 2 (volume.restrict B.carrier) := by
  have hm := B.compact.measurableSet
  letI : IsFiniteMeasure (volume.restrict B.carrier) := ⟨by
    rw [Measure.restrict_apply_univ]; exact B.compact.measure_lt_top⟩
  obtain ⟨K,hK⟩ := B.compact.exists_bound_of_continuousOn H.continuous
  apply estimate (MemLp.of_bound (H.continuous.aestronglyMeasurable hm) K
    ((ae_restrict_mem hm).mono hK)) (H.control.aestronglyMeasurable hm)
  rw [← B.measure]
  exact marginal H

end Box
end Curvature.Sharp.ScalarStrip
