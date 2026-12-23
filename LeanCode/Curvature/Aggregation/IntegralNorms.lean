import Curvature.AngularCutoff.Integral
import Curvature.Sharp.Background.Measures

/-!
# Integral norms

Lemma `st:fm144-1:integral-norms`. For a nonnegative measurable kernel K on a product of σ-finite
spaces the `L^p` norm of `∫K dν` is at most the integral of the section norms, for `1 ≤ p ≤ ∞`. For
`p = ∞` the inequality `K(x,y) ≤ ‖K(·,y)‖_∞` holds for almost every y at almost every x. Arrays
which are dominated by K have Bochner integrals with the same bound.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Aggregation.IntegralNorms

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {K : X × Y → ℝ≥0∞} {p : ℝ≥0∞}

/-- The section norms are measurable, so that B is defined. -/
theorem section_measurable [SFinite μ] (hK : Measurable K) (hp : 1 ≤ p) :
    Measurable fun y => eLpNorm (fun x => K (x,y)) p μ := by
  rcases eq_or_ne p ⊤ with rfl | ht
  · simp only [eLpNorm_exponent_top]
    exact (AngularCutoff.Integral.essential_supremum (σ := μ) hK).1
  · simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans_le hp).ne' ht,
      enorm_eq_self]
    exact ((hK.pow_const _).lintegral_prod_left').pow_const _

/-- Minkowski's integral inequality for `1 ≤ p ≤ ∞` in extended norms. -/
theorem integral_bound [SigmaFinite μ] [SigmaFinite ν] (hK : Measurable K) (hp : 1 ≤ p) :
    eLpNorm (fun x => ∫⁻ y, K (x,y) ∂ν) p μ ≤ ∫⁻ y, eLpNorm (fun x => K (x,y)) p μ ∂ν := by
  rcases eq_or_ne p ⊤ with rfl | ht
  · have hN := section_measurable (μ := μ) hK le_top
    have h1 : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, K (x,y) ≤ eLpNorm (fun x => K (x,y)) ⊤ μ :=
      Eventually.of_forall fun y => by
        rw [eLpNorm_exponent_top]
        exact enorm_ae_le_eLpNormEssSup (fun x => K (x,y)) μ
    have h2 : MeasurableSet {z : X × Y | K (z.1,z.2) ≤ eLpNorm (fun x => K (x,z.2)) ⊤ μ} :=
      measurableSet_le hK (hN.comp measurable_snd)
    rw [eLpNorm_exponent_top (f := fun x => ∫⁻ y, K (x,y) ∂ν)]
    refine eLpNormEssSup_le_of_ae_enorm_bound ?_
    filter_upwards [(Measure.ae_ae_comm h2).mpr h1] with x hx
    exact lintegral_mono_ae hx
  · exact Sharp.Background.minkowski hp ht.lt_top hK

theorem finite_ae [SFinite ν] (hK : Measurable K) (hp : 1 ≤ p)
    (h : eLpNorm (fun x => ∫⁻ y, K (x,y) ∂ν) p μ < ⊤) : ∀ᵐ x ∂μ, ∫⁻ y, K (x,y) ∂ν < ⊤ := by
  have hW : Measurable fun x => ∫⁻ y, K (x,y) ∂ν := hK.lintegral_prod_right'
  rcases eq_or_ne p ⊤ with rfl | ht
  · rw [eLpNorm_exponent_top] at h
    filter_upwards [enorm_ae_le_eLpNormEssSup (fun x => ∫⁻ y, K (x,y) ∂ν) μ] with x hx
    exact lt_of_le_of_lt hx h
  · have h0 := (zero_lt_one.trans_le hp).ne'
    have h1 := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top h0 ht h
    filter_upwards [ae_lt_top (hW.pow_const _) h1.ne] with x hx
    exact (ENNReal.rpow_lt_top_iff_of_pos (ENNReal.toReal_pos h0 ht)).mp hx

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The Bochner integrals of an array which is dominated by the kernel. -/
theorem array_bound [SigmaFinite μ] [SigmaFinite ν] (hK : Measurable K) (hp : 1 ≤ p)
    (hB : ∫⁻ y, eLpNorm (fun x => K (x,y)) p μ ∂ν < ⊤) {L : X × Y → V} (hL : Measurable L)
    (hb : ∀ z, ‖L z‖ₑ ≤ K z) :
    (∀ᵐ x ∂μ, Integrable (fun y => L (x,y)) ν) ∧ Measurable (fun x => ∫ y, L (x,y) ∂ν) ∧
      eLpNorm (fun x => ∫ y, L (x,y) ∂ν) p μ ≤ ∫⁻ y, eLpNorm (fun x => K (x,y)) p μ ∂ν := by
  haveI : SecondCountableTopology V := (AngularCutoff.Integral.fibre ℝ).2
  have h1 := integral_bound (μ := μ) (ν := ν) hK hp
  refine ⟨?_,(hL.stronglyMeasurable.integral_prod_right').measurable,
    (eLpNorm_mono_enorm fun x => ?_).trans h1⟩
  · filter_upwards [finite_ae hK hp (h1.trans_lt hB)] with x hx
    exact ⟨(hL.comp measurable_prodMk_left).aestronglyMeasurable,
      (lintegral_mono fun y => hb (x,y)).trans_lt hx⟩
  · exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => hb (x,y))

/-- The interpolation inequality between `L²` and `L^∞` on any measure space. -/
theorem square_interpolation {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {Z : Ω → V}
    (hZ : Measurable Z) (h2 : eLpNorm Z 2 ρ < ⊤) (ht : eLpNorm Z ⊤ ρ < ⊤) {p : ℝ} (hp : 2 < p) :
    MemLp Z (ENNReal.ofReal p) ρ ∧ (eLpNorm Z (ENNReal.ofReal p) ρ).toReal ≤
      (eLpNorm Z 2 ρ).toReal ^ (2/p) * (eLpNorm Z ⊤ ρ).toReal ^ (1 - 2/p) := by
  have hp0 : 0 < p := two_pos.trans hp
  have h3 : 2/p ≤ 1 := (div_le_one hp0).mpr hp.le
  have h4 : 0 ≤ 2/p := by positivity
  have h5 : ENNReal.ofReal (1 - (1 - 2/p)) / 2 + ENNReal.ofReal (1 - 2/p) / ⊤ =
      (ENNReal.ofReal p)⁻¹ := by
    rw [sub_sub_cancel,ENNReal.div_top,add_zero,← ENNReal.ofReal_inv_of_pos hp0,
      ← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_div_of_pos two_pos]
    congr 1
    field_simp
  have h := AngularCutoff.Integral.interpolation ℝ (θ := 1 - 2/p) ⟨by linarith,by linarith⟩ h5
    hZ h2 ht
  rw [sub_sub_cancel] at h
  exact ⟨h.1,h.2.1⟩

/-- Lemma `st:fm144-1:integral-norms`. -/
theorem integral_norms [SigmaFinite μ] [SigmaFinite ν] (hK : Measurable K) (hp : 1 ≤ p) :
    (Measurable (fun x => ∫⁻ y, K (x,y) ∂ν) ∧
      Measurable (fun y => eLpNorm (fun x => K (x,y)) p μ) ∧
      eLpNorm (fun x => ∫⁻ y, K (x,y) ∂ν) p μ ≤ ∫⁻ y, eLpNorm (fun x => K (x,y)) p μ ∂ν) ∧
    (∫⁻ y, eLpNorm (fun x => K (x,y)) p μ ∂ν < ⊤ → ∀ L : X × Y → V, Measurable L →
      (∀ z, ‖L z‖ₑ ≤ K z) →
        (∀ᵐ x ∂μ, Integrable (fun y => L (x,y)) ν) ∧ Measurable (fun x => ∫ y, L (x,y) ∂ν) ∧
          eLpNorm (fun x => ∫ y, L (x,y) ∂ν) p μ ≤
            ∫⁻ y, eLpNorm (fun x => K (x,y)) p μ ∂ν) ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (Z : Ω → V), Measurable Z →
      eLpNorm Z 2 ρ < ⊤ → eLpNorm Z ⊤ ρ < ⊤ →
        (∀ s : ℝ, 2 < s → MemLp Z (ENNReal.ofReal s) ρ ∧
          (eLpNorm Z (ENNReal.ofReal s) ρ).toReal ≤
            (eLpNorm Z 2 ρ).toReal ^ (2/s) * (eLpNorm Z ⊤ ρ).toReal ^ (1 - 2/s)) ∧
        eLpNorm Z 2 ρ ≤ eLpNorm Z 2 ρ ∧ eLpNorm Z ⊤ ρ ≤ eLpNorm Z ⊤ ρ :=
  ⟨⟨hK.lintegral_prod_right',section_measurable hK hp,integral_bound hK hp⟩,
    fun hB _ hL hb => array_bound hK hp hB hL hb,
    fun _ _ hZ h2 ht => ⟨fun _ hs => square_interpolation hZ h2 ht hs,le_rfl,le_rfl⟩⟩

end Curvature.Aggregation.IntegralNorms
