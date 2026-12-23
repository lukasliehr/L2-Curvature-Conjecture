import Curvature.Aggregation.CapInputs.GeometryClaims
import Curvature.Aggregation.CapInputs.ScalarData
import Curvature.Aggregation.TensorCoarea.Phase

/-!
# Supported coefficients on an actual slice

Lemma `st:fd137-2:absolute-caps`, the estimate for one cap. On a fixed slice, also on the two end
slices, the cap `A_σ^k[Y;v₁]` is the integral with the amplitude `Y ⊗ w_σ^{⊗k}` and the datum
`g = η_σ v₁`. The tensor coarea estimate on the slice with `b ≤ 2` and the area `πδ²` of the cap
give the factor `2πδ`. Since `λ v₁ = Λ v`, the weighted datum satisfies `‖λg‖₂ ≤ Λ γ_σ`, and
`Λδ = c_* √Λ`.
-/

open Filter Set MeasureTheory Metric
open scoped ENNReal Manifold Real Topology
noncomputable section

namespace Curvature.Aggregation.CapTransfer

open Angular (Space Sphere σ)
open CapInputs
open Initial.Differentiate (unit unit_measurable)
open Optical
open Optical.NormalData (Event)
open Spectral (integrand synthesis)
open TensorCoarea (LevelSlab Moment moment norm_of_squares ofPhase ofPhase_b ofPhase_sectionNorm)
open TransportCap (SliceFrame power power_continuous power_norm)

variable {S Kg : ℝ} {G : ChartedSlab S Kg} {h : AnnularDatum} {K : ℝ} (c : ChordCap G h K)

/-! ### The datum on the cap -/

/-- The datum `g = η_σ v₁` with `v₁ = (λ/Λ)⁻¹ v`. -/
def capDatum (ξ : Space) : ℂ := (c.η (unit ξ) : ℂ) * c.datum.h (-1) ξ

theorem capDatum_moment : Moment c.cap (capDatum c) := by
  have hΛ : 0 < c.datum.Λ := c.datum.Λ_pos
  have hb : Measurable (capDatum c) :=
    (Complex.measurable_ofReal.comp (c.borel_η.comp unit_measurable)).mul
      (TransportCap.Datum.h_borel _ _)
  refine Moment.of_annulus hΛ ⟨hb,fun ξ hξ => ?_,?_⟩ fun ξ _ hξ => ?_
  · rw [capDatum,TransportCap.Datum.h_off hξ,mul_zero]
  · refine (c.datum.square.const_mul 4).of_le hb.aestronglyMeasurable (.of_forall fun ξ => ?_)
    have h₁ := TransportCap.Datum.h_le (c := c.datum) (a := -1) (by norm_num) ξ
    rw [capDatum,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (c.mem_η _).1]
    calc _ ≤ 1 * (4 * ‖c.datum.h₀ ξ‖) :=
          mul_le_mul (c.mem_η _).2 h₁ (norm_nonneg _) zero_le_one
      _ = _ := by rw [one_mul]; norm_num
  · have h₀ : c.η (unit ξ) = 0 := c.off_cap _ hξ
    rw [capDatum,h₀,Complex.ofReal_zero,zero_mul]

/-- `‖λ g‖₂ ≤ Λ γ_σ`. -/
theorem capDatum_square : moment (capDatum c) ≤ ENNReal.ofReal (h.Λ * c.γ) := by
  have hΛ : 0 < h.Λ := ScalarPair.Λ_pos h
  have hγ : 0 ≤ c.γ := c.datum.γ_nonneg
  have h₁ (ξ : Space) : ‖‖ξ‖ • capDatum c ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (h.Λ ^ 2) * (ENNReal.ofReal (c.η (unit ξ)) * ‖h.v ξ‖ₑ ^ 2) := by
    have hη := c.mem_η (unit ξ)
    have h₂ : ‖‖ξ‖ • capDatum c ξ‖ ≤ c.η (unit ξ) * (h.Λ * ‖h.v ξ‖) := by
      by_cases hξ : ξ = 0
      · rw [hξ,norm_zero,zero_smul,norm_zero]
        have := (c.mem_η (unit 0)).1
        positivity
      · have h₃ : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
        have h₄ : c.datum.h (-1) ξ = (((‖ξ‖ / h.Λ) ^ (-1 : ℤ) : ℝ) : ℂ) * h.v ξ := rfl
        rw [norm_smul,capDatum,h₄,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,norm_norm,
          Real.norm_of_nonneg hη.1,zpow_neg_one,inv_div,Real.norm_of_nonneg (by positivity)]
        refine le_of_eq ?_
        field_simp
    have h₅ : ‖‖ξ‖ • capDatum c ξ‖ ^ 2 ≤ h.Λ ^ 2 * (c.η (unit ξ) * ‖h.v ξ‖ ^ 2) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) h₂ 2).trans ?_
      have h₆ : c.η (unit ξ) ^ 2 ≤ c.η (unit ξ) := by nlinarith [hη.1,hη.2]
      calc _ = c.η (unit ξ) ^ 2 * (h.Λ ^ 2 * ‖h.v ξ‖ ^ 2) := by ring
        _ ≤ c.η (unit ξ) * (h.Λ ^ 2 * ‖h.v ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_right h₆ (by positivity)
        _ = _ := by ring
    rw [← ofReal_norm,← ofReal_norm (h.v ξ),← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _),← ENNReal.ofReal_mul hη.1,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h₅
  have h₂ : moment (capDatum c) ^ 2 ≤ ENNReal.ofReal (h.Λ * c.γ) ^ 2 := by
    rw [moment,TensorCoarea.LevelSlab.norm_square]
    refine (lintegral_mono h₁).trans_eq ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_pow (mul_nonneg hΛ.le hγ),mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
    exact congrArg _ c.datum.γ_sq.symm
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).mp h₂

/-! ### The amplitude on the cap -/

section Amplitude

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (e : SliceFrame G.slab) (k : ℕ)
    (Y : Event → Sphere → W) {t : ℝ}

/-- The amplitude `Y ⊗ w_σ^{⊗k}`, where only the values of `Y` at the time `t` occur. -/
def sliceAmplitude (t : ℝ) (q : Event) (θ : Sphere) : PiLp 2 fun _ : Fin k → Fin 3 => W :=
  power k ((c.capData.operator e).w q θ) (Y (t,q.2) θ)

variable {c e k Y}

theorem amplitude_length {q : Event} (hq : q.1 ∈ Icc 0 S) {θ : Sphere} (hθ : θ ∈ c.cap) :
    ‖sliceAmplitude c e k Y t q θ‖ ≤ (K * h.c) ^ k * ‖Y (t,q.2) θ‖ := by
  rw [sliceAmplitude,power_norm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    ((c.capData.operator e).bound_w q ⟨hq,mem_univ _⟩ θ hθ) k) (norm_nonneg _)

theorem amplitude_section [FiniteDimensional ℂ W] [MeasurableSpace W] [BorelSpace W]
    (hY : Measurable (((univ : Set Space) ×ˢ c.cap).restrict fun p => Y (t,p.1) p.2))
    (hb : ∀ x, ∃ C, ∀ θ ∈ c.cap, ‖Y (t,x) θ‖ ≤ C) :
    LevelSlab.FixedSection (Icc 0 S) c.cap (sliceAmplitude c e k Y t) := by
  letI := FiniteDimensional.proper_rclike ℂ W
  have hK : 0 ≤ (K * h.c) ^ k :=
    pow_nonneg (mul_nonneg (zero_le_one.trans c.one_le) h.c_pos.le) k
  refine ⟨?_,fun s hs x => ?_⟩
  · have h₁ : Measurable fun z : LevelSlab.Slab (Icc 0 S) Space × c.cap =>
        (c.capData.operator e).w z.1 z.2 :=
      (c.capData.operator e).borel_w.comp
        (((measurable_subtype_coe.comp measurable_fst).prodMk
          (measurable_subtype_coe.comp measurable_snd)).subtype_mk
            (h := fun z => ⟨z.1.2,z.2.2⟩))
    have h₂ : Measurable fun z : LevelSlab.Slab (Icc 0 S) Space × c.cap => Y (t,z.1.1.2) z.2 :=
      hY.comp ((((measurable_snd.comp measurable_subtype_coe).comp measurable_fst).prodMk
        (measurable_subtype_coe.comp measurable_snd)).subtype_mk
          (h := fun z => ⟨mem_univ _,z.2.2⟩))
    exact (power_continuous (W := W) k).measurable.comp (h₁.prodMk h₂)
  · obtain ⟨C,hC⟩ := hb x
    refine ⟨(K * h.c) ^ k * C,fun θ hθ => (amplitude_length (q := (s,x)) hs hθ).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (hC θ hθ) hK

/-- The cap at a point of the slice is the integral with the amplitude `Y ⊗ w_σ^{⊗k}` and the datum
`η_σ v₁`. -/
theorem slice_synthesis [FiniteDimensional ℂ W] [MeasurableSpace W] [BorelSpace W]
    (ht : t ∈ Icc 0 S)
    (hY : Measurable (((univ : Set Space) ×ˢ c.cap).restrict fun p => Y (t,p.1) p.2))
    (hb : ∀ x, ∃ C, ∀ θ ∈ c.cap, ‖Y (t,x) θ‖ ≤ C) (x : Space) :
    c.signed e (-1) k Y (t,x) = synthesis ((ofPhase G.phase).phase (t,x))
      (sliceAmplitude c e k Y t (t,x)) (capDatum c) := by
  obtain ⟨C,hC⟩ := hb x
  have h₁ : Measurable (((Icc (0:ℝ) S ×ˢ (univ : Set Space)) ×ˢ c.cap).restrict
      (Function.uncurry fun (q : Event) θ => Y (t,q.2) θ)) := by
    have h : Measurable fun p : ↥((Icc (0:ℝ) S ×ˢ (univ : Set Space)) ×ˢ c.cap) =>
        (⟨(p.1.1.2,p.1.2),⟨mem_univ _,p.2.2⟩⟩ : ↥((univ : Set Space) ×ˢ c.cap)) :=
      Measurable.subtype_mk (((measurable_snd.comp measurable_fst).comp
        measurable_subtype_coe).prodMk (measurable_snd.comp measurable_subtype_coe))
    exact hY.comp h
  have h₂ := (c.spectral_cap e (a := -1) (by norm_num) k (X := fun q θ => Y (t,q.2) θ) h₁
    (q := (t,x)) ht (M := max C 0) (fun θ hθ => (hC θ hθ).trans (le_max_left _ _))
      (le_max_right _ _)).1
  refine Eq.trans h₂ (integral_congr_ae (.of_forall fun ξ => ?_))
  by_cases hξ : ξ = 0
  · subst hξ
    exact (Spectral.integrand_origin _ _ _).trans (Spectral.integrand_origin _ _ _).symm
  · refine (Spectral.integrand_apply _ _ _ hξ).trans
      (Eq.trans ?_ (Spectral.integrand_apply _ _ _ hξ).symm)
    rw [Point.amplitude,smul_smul,capDatum]
    refine congrArg₂ (· • ·) ?_ rfl
    change Complex.exp (Complex.I * ↑(‖ξ‖ * G.phase.phase (unit ξ) (t,x))) * _ * _ =
      Complex.exp (Complex.I * ↑(‖ξ‖ * G.phase.phase (unit ξ) (t,x))) * _
    change _ * _ * (c.η (unit ξ) : ℂ) = _
    ring

end Amplitude

end Curvature.Aggregation.CapTransfer
