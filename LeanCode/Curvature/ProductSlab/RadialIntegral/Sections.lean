import Curvature.Fourier.TimeSlices.Integrate
import Curvature.ProductSlab.RadialCap.Pullback

/-!
# Families of square integrable sections

For Lemma `st:fd161-2:radial-integral`. A kernel on `X × Y` whose sections have integrable norms in
`L²(Y)` gives a Bochner integrable family. Its integral is represented by the scalar integral, which
converges absolutely almost everywhere, and the integral of the modulus obeys the same bound by
Minkowski's inequality. For `X = Γ × Θ` with a finite measure on `Θ` the sections are controlled by
the norms over `Θ × Y`, and the integral over `Θ` can be taken first.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Fourier (mixedSize mixed_integral)
open Fourier.ProductL2 (slice slice_eq slice_zero coe_slice stronglyMeasurable_slice
  measurable_norm)
open Fourier.TimeSlices (integrate_joint)

section Sections

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {ξ : Measure X} {μ : Measure Y}
    {K K' : X × Y → ℂ}

omit [MeasurableSpace X] in
theorem slice_enorm_le (K : X × Y → ℂ) (x : X) :
    ‖slice μ K x‖ₑ ≤ eLpNorm (fun y => K (x,y)) 2 μ := by
  by_cases h : MemLp (fun y => K (x,y)) 2 μ
  · rw [slice_eq h,Lp.enorm_toLp]
  · rw [slice_zero h,enorm_zero]
    exact zero_le

omit [MeasurableSpace X] in
theorem slice_congr {x : X} (h : (fun y => K (x,y)) =ᵐ[μ] fun y => K' (x,y)) :
    slice μ K x = slice μ K' x := by
  by_cases h' : MemLp (fun y => K' (x,y)) 2 μ
  · rw [slice_eq h',slice_eq ((memLp_congr_ae h).mpr h')]
    exact MemLp.toLp_congr _ _ h
  · rw [slice_zero h',slice_zero fun h₀ => h' ((memLp_congr_ae h).mp h₀)]

variable [SigmaFinite μ]

theorem sections_measurable (hK : AEStronglyMeasurable K (ξ.prod μ)) :
    AEMeasurable (fun x => eLpNorm (fun y => K (x,y)) 2 μ) ξ :=
  (measurable_norm μ hK.stronglyMeasurable_mk).aemeasurable.congr
    ((Measure.ae_ae_of_ae_prod hK.ae_eq_mk).mono fun _ hx => (eLpNorm_congr_ae hx).symm)

theorem slice_aemeasurable [SeparableSpace (Lp ℝ 2 μ)] (hK : AEStronglyMeasurable K (ξ.prod μ)) :
    AEStronglyMeasurable (slice μ K) ξ :=
  ⟨slice μ (hK.mk K),stronglyMeasurable_slice μ hK.stronglyMeasurable_mk,
    (Measure.ae_ae_of_ae_prod hK.ae_eq_mk).mono fun _ hx => slice_congr hx⟩

/-- The integral of the sections of a kernel in `L²(Y)`. The scalar integrals converge absolutely
almost everywhere, represent the Bochner integral, and the integral of the modulus has at most the
integrated norm. -/
theorem integral_slices [SigmaFinite ξ] [SeparableSpace (Lp ℝ 2 μ)]
    (hK : AEStronglyMeasurable K (ξ.prod μ))
    (hf : ∫⁻ x, eLpNorm (fun y => K (x,y)) 2 μ ∂ξ < ⊤) :
    (∀ᵐ x ∂ξ, MemLp (fun y => K (x,y)) 2 μ) ∧ Integrable (slice μ K) ξ ∧
    (∀ᵐ y ∂μ, Integrable (fun x => K (x,y)) ξ) ∧
    ⇑(∫ x, slice μ K x ∂ξ) =ᵐ[μ] (fun y => ∫ x, K (x,y) ∂ξ) ∧
    (∀ᵐ y ∂μ, ∫⁻ x, ‖K (x,y)‖ₑ ∂ξ < ⊤) ∧
    eLpNorm (fun y => ∫⁻ x, ‖K (x,y)‖ₑ ∂ξ) 2 μ ≤ ∫⁻ x, eLpNorm (fun y => K (x,y)) 2 μ ∂ξ := by
  have hm : ∀ᵐ x ∂ξ, MemLp (fun y => K (x,y)) 2 μ := by
    filter_upwards [hK.prodMk_left,ae_lt_top' (sections_measurable hK) hf.ne] with x h₁ h₂
    exact ⟨h₁,h₂⟩
  have hi : Integrable (slice μ K) ξ :=
    ⟨slice_aemeasurable hK,(lintegral_mono fun x => slice_enorm_le K x).trans_lt hf⟩
  let k (z : Y × X) : ℂ := K z.swap
  have hk : AEStronglyMeasurable k (μ.prod ξ) := hK.prod_swap
  have hs : mixedSize μ ξ 2 k = ∫⁻ x, eLpNorm (fun y => K (x,y)) 2 μ ∂ξ := by
    refine lintegral_congr fun x => ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
    rfl
  have h := mixed_integral (by norm_num : (1:ℝ≥0∞) ≤ 2) (by norm_num) hk (hs.trans_lt hf)
  refine ⟨hm,hi,h.2.2.1,?_,h.2.1,h.2.2.2.2.2.2.1.trans_eq hs⟩
  have he : ∀ᵐ x ∂ξ, (fun y => hK.mk K (x,y)) =ᵐ[μ] slice μ K x := by
    filter_upwards [Measure.ae_ae_of_ae_prod hK.ae_eq_mk,hm] with x h₁ h₂
    exact EventuallyEq.trans (EventuallyEq.symm h₁) (coe_slice h₂).symm
  have hw : ∀ᵐ z ∂μ.prod ξ, K z.swap = hK.mk K z.swap :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hK.ae_eq_mk
  have hy : ∀ᵐ y ∂μ, ∫ x, hK.mk K (x,y) ∂ξ = ∫ x, K (x,y) ∂ξ :=
    (Measure.ae_ae_of_ae_prod hw).mono fun y h => (integral_congr_ae h).symm
  exact (integrate_joint hi hK.stronglyMeasurable_mk he).2.2.symm.trans hy

end Sections

section Angle

variable {Γ Θ Y : Type*} [MeasurableSpace Γ] [MeasurableSpace Θ] [MeasurableSpace Y]
    {ν : Measure Γ} {τ : Measure Θ} {μ : Measure Y} [IsFiniteMeasure τ] [SigmaFinite μ]
    {K K' : (Γ × Θ) × Y → ℂ} {k : Θ × Y → ℂ}

theorem swap_norm {g : Y × Θ → ℂ} (hg : AEStronglyMeasurable g (μ.prod τ)) :
    eLpNorm (fun z : Θ × Y => g (z.2,z.1)) 2 (τ.prod μ) = eLpNorm g 2 (μ.prod τ) :=
  eLpNorm_comp_measurePreserving hg Measure.measurePreserving_swap

omit [IsFiniteMeasure τ] in
/-- The Cauchy-Schwarz inequality for the norms of the sections over a finite measure. -/
theorem angle_bound (hk : AEStronglyMeasurable k (τ.prod μ)) :
    ∫⁻ θ, eLpNorm (fun y => k (θ,y)) 2 μ ∂τ ≤ τ univ ^ (1/2:ℝ) * eLpNorm k 2 (τ.prod μ) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := τ) one_le_two
    (sections_measurable hk).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm] at h
  simp only [enorm_eq_self] at h
  have hs : eLpNorm (fun θ => eLpNorm (fun y => k (θ,y)) 2 μ) 2 τ = eLpNorm k 2 (τ.prod μ) := by
    refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
    rw [square_extended,square_lintegral,lintegral_prod _ (hk.enorm.pow_const 2)]
    exact lintegral_congr fun θ => square_lintegral _ _
  rw [hs,mul_comm] at h
  refine h.trans_eq ?_
  norm_num

/-- The integral over the finite factor of the sections of a square integrable class. -/
theorem angle_first [SeparableSpace (Lp ℝ 2 μ)] (hk : AEStronglyMeasurable k (τ.prod μ))
    {F : Lp ℂ 2 (μ.prod τ)} (h : F =ᵐ[μ.prod τ] fun z => k (z.2,z.1)) :
    Integrable (slice μ k) τ ∧ ∫ θ, slice μ k θ ∂τ = partialIntegral μ τ F := by
  have hn : eLpNorm k 2 (τ.prod μ) = eLpNorm F 2 (μ.prod τ) :=
    (swap_norm ((Lp.aestronglyMeasurable F).congr h)).trans (eLpNorm_congr_ae h).symm
  have hs := integral_slices hk ((angle_bound hk).trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _)) (hn ▸ (Lp.memLp F).2)))
  exact ⟨hs.2.1,Lp.ext (hs.2.2.2.1.trans (partialIntegral_ae h).symm)⟩

theorem kernel_section (hK : AEStronglyMeasurable K ((ν.prod τ).prod μ)) :
    ∀ᵐ γ ∂ν, AEStronglyMeasurable (fun z : Θ × Y => K ((γ,z.1),z.2)) (τ.prod μ) :=
  (hK.comp_quasiMeasurePreserving
    ((measurePreserving_prodAssoc ν τ μ).symm _).quasiMeasurePreserving).prodMk_left

/-- The integrated norm of the sections over `Γ × Θ`. -/
theorem parameter_bound (hK : AEStronglyMeasurable K ((ν.prod τ).prod μ)) {N : Γ → ℝ≥0∞}
    (hb : ∀ᵐ γ ∂ν, τ univ ^ (1/2:ℝ) * eLpNorm (fun z : Θ × Y => K ((γ,z.1),z.2)) 2 (τ.prod μ) ≤
      N γ) :
    ∫⁻ w, eLpNorm (fun y => K (w,y)) 2 μ ∂ν.prod τ ≤ ∫⁻ γ, N γ ∂ν := by
  rw [lintegral_prod _ (sections_measurable hK)]
  refine lintegral_mono_ae ?_
  filter_upwards [kernel_section hK,hb] with γ h₁ h₂
  exact (angle_bound h₁).trans h₂

/-- Kernels which agree almost everywhere for almost every parameter agree in the product. -/
theorem kernel_congr (hK : AEStronglyMeasurable K ((ν.prod τ).prod μ))
    (hK' : AEStronglyMeasurable K' ((ν.prod τ).prod μ))
    (h : ∀ᵐ γ ∂ν, (fun z : Θ × Y => K ((γ,z.1),z.2)) =ᵐ[τ.prod μ] fun z => K' ((γ,z.1),z.2)) :
    K =ᵐ[(ν.prod τ).prod μ] K' := by
  have hq := ((measurePreserving_prodAssoc ν τ μ).symm _).quasiMeasurePreserving
  have hd := (hK.sub hK').comp_quasiMeasurePreserving hq
  have hz : ∫⁻ z, ‖((K - K') ∘ (MeasurableEquiv.prodAssoc : (Γ × Θ) × Y ≃ᵐ Γ × Θ × Y).symm) z‖ₑ
      ∂ν.prod (τ.prod μ) = 0 := by
    rw [lintegral_prod _ hd.enorm]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h] with γ hγ
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hγ] with z hz
    change ‖K ((γ,z.1),z.2) - K' ((γ,z.1),z.2)‖ₑ = 0
    rw [hz,sub_self,enorm_zero]
  rw [lintegral_eq_zero_iff' hd.enorm] at hz
  filter_upwards [(measurePreserving_prodAssoc ν τ μ).quasiMeasurePreserving.ae hz] with z hz
  have h' : ‖K z - K' z‖ₑ = 0 := hz
  exact sub_eq_zero.mp (enorm_eq_zero.mp h')

end Angle

end Curvature.ProductSlab.FixedPhase
