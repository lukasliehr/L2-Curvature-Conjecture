import Curvature.ProductSlab.Atoms.Budget
import Curvature.ProductSlab.Atoms.NullForm.Divergence

/-!
# Weighted pullbacks and partial integrals of square integrable classes

For Lemma `st:fd161-2:radial-cap`. A weight c and a map Φ with `∫|c|²(p∘Φ) ≤ C²∫p` for all Borel
`p ≥ 0` give the bounded map `g ↦ c·(g∘Φ)` between the `L²` spaces, independent of the versions.
Integration over a finite second factor is bounded by the Cauchy-Schwarz inequality and Tonelli.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

section Pullback

variable {Z V : Type*} [MeasurableSpace Z] [MeasurableSpace V] {m : Measure Z} {ν : Measure V}
    {c : Z → ℂ} {Φ : Z → V} {C : ℝ}

/-- A weight c and a map Φ which preserves null sets, with `∫|c|²(p∘Φ) ≤ C²∫p` for nonnegative
Borel functions p. -/
structure WeightedMap (c : Z → ℂ) (Φ : Z → V) (m : Measure Z) (ν : Measure V) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  weight : AEStronglyMeasurable c m
  level : AEMeasurable Φ m
  ac : m.map Φ ≪ ν
  bound : ∀ p : V → ℝ≥0∞, Measurable p →
    ∫⁻ z, ‖c z‖ₑ ^ 2 * p (Φ z) ∂m ≤ ENNReal.ofReal C ^ 2 * ∫⁻ v, p v ∂ν

namespace WeightedMap

variable (H : WeightedMap c Φ m ν C)
include H

theorem ae_comp {Q : V → Prop} (h : ∀ᵐ v ∂ν, Q v) : ∀ᵐ z ∂m, Q (Φ z) :=
  ae_of_ae_map H.level (H.ac.ae_le h)

theorem measurable {g : V → ℂ} (hg : AEStronglyMeasurable g ν) :
    AEStronglyMeasurable (fun z => c z * g (Φ z)) m :=
  H.weight.mul ((hg.mono_ac H.ac).comp_aemeasurable H.level)

theorem eLpNorm_le {g : V → ℂ} (hg : AEStronglyMeasurable g ν) :
    eLpNorm (fun z => c z * g (Φ z)) 2 m ≤ ENNReal.ofReal C * eLpNorm g 2 ν := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
  rw [mul_pow,square_lintegral,square_lintegral]
  have he : (fun z => ‖c z * g (Φ z)‖ₑ ^ 2) =ᵐ[m]
      fun z => ‖c z‖ₑ ^ 2 * ‖hg.mk g (Φ z)‖ₑ ^ 2 := by
    filter_upwards [H.ae_comp hg.ae_eq_mk] with z hz
    rw [enorm_mul,mul_pow,hz]
  rw [lintegral_congr_ae he]
  refine (H.bound (fun v => ‖hg.mk g v‖ₑ ^ 2)
    (hg.stronglyMeasurable_mk.measurable.enorm.pow_const 2)).trans_eq (congrArg _ ?_)
  exact lintegral_congr_ae (hg.ae_eq_mk.symm.mono fun v hv => by simp only [hv])

theorem memLp {g : V → ℂ} (hg : MemLp g 2 ν) : MemLp (fun z => c z * g (Φ z)) 2 m :=
  ⟨H.measurable hg.1,(H.eLpNorm_le hg.1).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.2)⟩

theorem congr {g f : V → ℂ} (h : g =ᵐ[ν] f) :
    (fun z => c z * g (Φ z)) =ᵐ[m] fun z => c z * f (Φ z) := by
  filter_upwards [H.ae_comp h] with z hz
  exact congrArg (c z * ·) hz

/-- The bounded map `g ↦ c·(g∘Φ)`. -/
def map : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 m := LinearMap.mkContinuous
  { toFun := fun g => (H.memLp (Lp.memLp g)).toLp _
    map_add' := fun g f => by
      refine Lp.ext ((MemLp.coeFn_toLp _).trans ((H.congr (Lp.coeFn_add g f)).trans ?_))
      filter_upwards [Lp.coeFn_add ((H.memLp (Lp.memLp g)).toLp _)
        ((H.memLp (Lp.memLp f)).toLp _),(H.memLp (Lp.memLp g)).coeFn_toLp,
        (H.memLp (Lp.memLp f)).coeFn_toLp] with z h₁ h₂ h₃
      rw [h₁,Pi.add_apply,Pi.add_apply,h₂,h₃,mul_add]
    map_smul' := fun a g => by
      refine Lp.ext ((MemLp.coeFn_toLp _).trans ((H.congr (Lp.coeFn_smul a g)).trans ?_))
      filter_upwards [Lp.coeFn_smul a ((H.memLp (Lp.memLp g)).toLp _),
        (H.memLp (Lp.memLp g)).coeFn_toLp] with z h₁ h₂
      rw [RingHom.id_apply,h₁,Pi.smul_apply,Pi.smul_apply,h₂,smul_eq_mul,smul_eq_mul]
      ring } C fun g => by
    change ‖(H.memLp (Lp.memLp g)).toLp _‖ ≤ _
    rw [Lp.norm_toLp,Lp.norm_def,← ENNReal.toReal_ofReal H.nonneg,← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp g).2.ne)
      (H.eLpNorm_le (Lp.memLp g).1)

/-- The class of `c·(g∘Φ)` does not depend on the version of g. -/
theorem map_ae {g : Lp ℂ 2 ν} {f : V → ℂ} (h : g =ᵐ[ν] f) :
    H.map g =ᵐ[m] fun z => c z * f (Φ z) :=
  (MemLp.coeFn_toLp (H.memLp (Lp.memLp g))).trans (H.congr h)

theorem norm_map_le (g : Lp ℂ 2 ν) : ‖H.map g‖ ≤ C * ‖g‖ :=
  (H.map.le_opNorm g).trans (mul_le_mul_of_nonneg_right
    (LinearMap.mkContinuous_norm_le _ H.nonneg _) (norm_nonneg _))

end WeightedMap

end Pullback

section Partial

variable {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ] {μ : Measure Y} {τ : Measure Θ}
    [IsFiniteMeasure τ] {g f : Y × Θ → ℂ}

/-- The Cauchy-Schwarz inequality in the second factor, for the integral of the modulus. -/
theorem partial_bound (hg : AEStronglyMeasurable g (μ.prod τ)) :
    eLpNorm (fun y => ∫⁻ θ, ‖g (y,θ)‖ₑ ∂τ) 2 μ ≤ τ univ ^ (1/2:ℝ) * eLpNorm g 2 (μ.prod τ) := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
  have hu : (τ univ ^ (1/2:ℝ)) ^ 2 = τ univ := by
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  rw [mul_pow,square_extended,square_lintegral,hu,
    lintegral_prod _ (hg.enorm.pow_const 2),← lintegral_const_mul'' _
      (hg.enorm.pow_const 2).lintegral_prod_right']
  refine lintegral_mono_ae ?_
  filter_upwards [hg.prodMk_left] with y hy
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := τ) one_le_two hy
  rw [eLpNorm_one_eq_lintegral_enorm] at h
  have h' := pow_le_pow_left' h 2
  rw [mul_pow,square_lintegral,mul_comm,
    show (1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal) = (1/2:ℝ) by norm_num,hu] at h'
  exact h'

theorem partial_integrable (hg : MemLp g 2 (μ.prod τ)) :
    ∀ᵐ y ∂μ, Integrable (fun θ => g (y,θ)) τ := by
  have hm : AEMeasurable (fun y => ∫⁻ θ, ‖g (y,θ)‖ₑ ∂τ) μ := hg.1.enorm.lintegral_prod_right'
  have hf : ∫⁻ y, (∫⁻ θ, ‖g (y,θ)‖ₑ ∂τ) ^ 2 ∂μ ≠ ⊤ := by
    rw [← square_extended]
    exact ENNReal.pow_ne_top ((partial_bound hg.1).trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _)) hg.2)).ne
  filter_upwards [hg.1.prodMk_left,ae_lt_top' (hm.pow_const 2) hf] with y hy h
  exact ⟨hy,((ENNReal.pow_lt_top_iff).mp h).resolve_right two_ne_zero⟩

theorem partial_memLp (hg : MemLp g 2 (μ.prod τ)) : MemLp (fun y => ∫ θ, g (y,θ) ∂τ) 2 μ := by
  refine ⟨hg.1.integral_prod_right',?_⟩
  refine ((eLpNorm_mono_enorm fun y => ?_).trans (partial_bound hg.1)).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _)) hg.2)
  exact (enorm_integral_le_lintegral_enorm _).trans_eq (enorm_eq_self _).symm

theorem partial_congr (h : g =ᵐ[μ.prod τ] f) :
    (fun y => ∫ θ, g (y,θ) ∂τ) =ᵐ[μ] fun y => ∫ θ, f (y,θ) ∂τ :=
  (Measure.ae_ae_eq_curry_of_prod h).mono fun _ hy => integral_congr_ae hy

variable (μ τ) in
/-- Integration over a finite second factor as a bounded map of the `L²` classes. -/
def partialIntegral : Lp ℂ 2 (μ.prod τ) →L[ℂ] Lp ℂ 2 μ := LinearMap.mkContinuous
  { toFun := fun g => (partial_memLp (Lp.memLp g)).toLp _
    map_add' := fun g f => by
      refine Lp.ext ((MemLp.coeFn_toLp _).trans ((partial_congr (Lp.coeFn_add g f)).trans ?_))
      filter_upwards [Lp.coeFn_add ((partial_memLp (Lp.memLp g)).toLp _)
        ((partial_memLp (Lp.memLp f)).toLp _),(partial_memLp (Lp.memLp g)).coeFn_toLp,
        (partial_memLp (Lp.memLp f)).coeFn_toLp,partial_integrable (Lp.memLp g),
        partial_integrable (Lp.memLp f)] with y h₁ h₂ h₃ i₁ i₂
      rw [h₁,Pi.add_apply,h₂,h₃]
      exact integral_add i₁ i₂
    map_smul' := fun a g => by
      refine Lp.ext ((MemLp.coeFn_toLp _).trans ((partial_congr (Lp.coeFn_smul a g)).trans ?_))
      filter_upwards [Lp.coeFn_smul a ((partial_memLp (Lp.memLp g)).toLp _),
        (partial_memLp (Lp.memLp g)).coeFn_toLp] with y h₁ h₂
      rw [RingHom.id_apply,h₁,Pi.smul_apply,h₂]
      exact integral_smul a _ } (τ univ ^ (1/2:ℝ)).toReal fun g => by
    change ‖(partial_memLp (Lp.memLp g)).toLp _‖ ≤ _
    rw [Lp.norm_toLp,Lp.norm_def,← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (measure_ne_top _ _)).ne (Lp.memLp g).2.ne) ?_
    refine (eLpNorm_mono_enorm fun y => ?_).trans (partial_bound (Lp.memLp g).1)
    exact (enorm_integral_le_lintegral_enorm _).trans_eq (enorm_eq_self _).symm

theorem partialIntegral_ae {G : Lp ℂ 2 (μ.prod τ)} (h : G =ᵐ[μ.prod τ] f) :
    partialIntegral μ τ G =ᵐ[μ] fun y => ∫ θ, f (y,θ) ∂τ :=
  (MemLp.coeFn_toLp (partial_memLp (Lp.memLp G))).trans (partial_congr h)

end Partial

end Curvature.ProductSlab.FixedPhase
