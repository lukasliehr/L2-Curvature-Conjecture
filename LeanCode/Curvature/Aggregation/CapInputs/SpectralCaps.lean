import Curvature.Aggregation.SpectralPoint
import Curvature.TransportCap.Coarea

/-!
# Caps as integrals against the spectral datum

The radial claims of Definition `st:fm137-1:physical-cap-input`. On the annulus the tests in
`λ²dλ` and `λ⁴dλ` are equivalent, so the radial transform `F_a` of a cap datum is the one of Lemma
`st:coarea:radial-plancherel` with multiplier one at every angle and every level. At a point where
the symbol is bounded in angle, Fubini's theorem identifies the cap with the absolutely convergent
integral against the weighted spectral datum.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere σ)
open Initial.Differentiate (unit)
open TransportCap (power power_norm power_continuous)
open TransportCap.Datum (ray_norm density density_norm density_one density_two density_off
  annulus_pos h_borel h_le h_off)

variable (c : TransportCap.Datum) {a : ℤ} {ω : Sphere}

/-- The weighted datum `(λ/Λ)^a h₀` is an annular `L²` datum. -/
theorem spectral_datum (ha : a ∈ Icc (-2:ℤ) 1) :
    Spectral.Datum (Spectral.annulus c.Λ) (c.h a) where
  borel := h_borel c a
  off _ hξ := h_off hξ
  square := (c.square.const_mul 4).of_le (h_borel c a).aestronglyMeasurable
    (.of_forall fun ξ => (h_le ha ξ).trans_eq (by rw [norm_mul]; norm_num))

theorem annulus_support : Spectral.Support (Spectral.annulus c.Λ) :=
  Spectral.annulus_support c.Λ_pos

/-- `H` is integrable and `λH` is square integrable. -/
theorem spectral_integrable (ha : a ∈ Icc (-2:ℤ) 1) :
    Integrable (c.h a) ∧ MemLp (fun ξ => ‖ξ‖ • c.h a ξ) 2 := by
  have d := (spectral_datum c ha).plancherel (annulus_support c)
  refine ⟨(spectral_datum c ha).integrable (annulus_support c),?_⟩
  refine d.second.congr_norm (((measurable_norm.smul (h_borel c a))).aestronglyMeasurable) ?_
  refine .of_forall fun ξ => ?_
  by_cases hξ : ξ = 0
  · subst hξ
    simp [Initial.RadialPlancherel.weighted]
  · rw [Initial.RadialPlancherel.weighted,Initial.RadialPlancherel.input,
      (Initial.RadialPlancherel.extension measurable_one).2.1 ⟨‖ξ‖,norm_pos_iff.mpr hξ⟩]
    simp

private theorem mass_density (a : ℤ) (ω : Sphere) :
    c.mass a ω < ⊤ ↔ ∫⁻ r in Ioi (0:ℝ), ‖density c a ω r‖ₑ ^ 2 < ⊤ := by
  refine ⟨fun h => (density_two (c := c) (a := a) (ω := ω)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h),fun h => ?_⟩
  have hl : 0 < c.Λ / 2 := half_pos c.Λ_pos
  have h1 : c.mass a ω ≤ ENNReal.ofReal ((c.Λ / 2) ^ 2)⁻¹ *
      ∫⁻ r in c.annulus, ‖density c a ω r‖ₑ ^ 2 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
    have hr0 := annulus_pos hr
    rw [density_norm,mul_pow,sq (ENNReal.ofReal (r ^ 2)),mul_assoc,← mul_assoc]
    refine le_mul_of_one_le_left' ?_
    rw [← ENNReal.ofReal_mul (by positivity),ENNReal.one_le_ofReal,inv_mul_eq_div,
      one_le_div (by positivity)]
    exact pow_le_pow_left₀ hl.le hr.1 2
  exact h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((lintegral_mono_set fun r hr => annulus_pos hr).trans_lt h))

/-- On the annulus the radial tests in `λ²dλ` and in `λ⁴dλ` are equivalent. -/
theorem radial_tests (a : ℤ) (ω : Sphere) : c.mass a ω < ⊤ ↔
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r ^ 4) * ‖c.h a (r • (ω : Space))‖ₑ ^ 2 < ⊤ := by
  have hd (r : ℝ) : ENNReal.ofReal (r ^ 4) * ‖c.h a (r • (ω : Space))‖ₑ ^ 2 =
      ‖density c a ω r‖ₑ ^ 2 := by
    rw [density_norm,mul_pow,← ENNReal.ofReal_pow (sq_nonneg r),← pow_mul]
  simp only [hd]
  exact mass_density c a ω

/-- The exceptional angles of the cap definition are the ones of the radial Plancherel lemma, where
the test in `λ⁴dλ` is joined by the integrability of `H` in `λ²dλ`. -/
theorem good_iff (a : ℤ) (ω : Sphere) :
    c.mass a ω < ⊤ ↔ ω ∉ Spectral.exceptional (c.h a) := by
  have hd (r : ℝ) : c.h a (r • (ω : Space)) * (r:ℂ) ^ 2 = density c a ω r := rfl
  rw [Spectral.mem_exceptional]
  simp only [hd]
  constructor
  · rintro h (h1 | h1)
    · refine absurd h1 (ne_of_lt ((density_one (c := c) (a := a) (ω := ω)).trans_lt ?_))
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h.ne)
    · exact absurd h1 ((mass_density c a ω).mp h).ne
  · exact fun h => (mass_density c a ω).mpr (lt_top_iff_ne_top.mpr fun h1 => h (.inr h1))

/-- The radial transform of the cap definition is the one of the radial Plancherel lemma with
multiplier one, at every angle and every level. -/
theorem radial_eq (a : ℤ) (ω : Sphere) (s : ℝ) : c.F a ω s = Spectral.F (c.h a) s ω := by
  by_cases h : c.mass a ω < ⊤
  · rw [Spectral.F_apply ((good_iff c a ω).mp h),TransportCap.Datum.F,if_pos h]
    refine (setIntegral_congr_fun measurableSet_Icc fun r _ => ?_).trans
      (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := c.annulus) measurableSet_Ioi
        (fun r hr => annulus_pos hr) fun r hr => ?_).symm
    · exact (mul_assoc _ _ _).symm
    · have h1 : density c a ω r = 0 := density_off hr.1 hr.2
      rw [mul_assoc]
      exact mul_eq_zero_of_right _ h1
  · rw [TransportCap.Datum.F_bad h,
      Spectral.F_exceptional (not_not.mp fun h1 => h ((good_iff c a ω).mpr h1))]
    rfl

/-- Off one null set of angles the radial transform is the radial integral at every level. -/
theorem radial_integral (ha : a ∈ Icc (-2:ℤ) 1) : ∀ᵐ ω ∂σ, ∀ s, c.F a ω s =
    ∫ r in Ioi (0:ℝ), Complex.exp (Complex.I * ↑(r * s)) * c.h a (r • (ω : Space)) *
      (r:ℂ) ^ 2 := by
  filter_upwards [c.good_ae ha] with ω hω s
  rw [radial_eq,Spectral.F_apply ((good_iff c a ω).mp hω)]

namespace Point

variable {X W : Type*} [MeasurableSpace X] {A : Set X} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [MeasurableSpace W] [BorelSpace W] (o : TransportCap.Operator A)
    {k : ℕ} {H : X → Sphere → W}

/-- The angular amplitude `η_ν (w^{⊗k} ⊗ H)` at a point, which vanishes off the cap. -/
def amplitude (k : ℕ) (H : X → Sphere → W) (x : X) (ω : Sphere) :
    PiLp 2 fun _ : Fin k → Fin 3 => W := (o.η ω : ℂ) • power k (o.w x ω) (H x ω)

variable {x : X} {M : ℝ} (hx : x ∈ A)
include hx

omit [FiniteDimensional ℂ W] [MeasurableSpace W] [BorelSpace W] in
theorem amplitude_le (hM : ∀ ω ∈ o.cap, ‖H x ω‖ ≤ M) (h0 : 0 ≤ M) (ω : Sphere) :
    ‖amplitude o k H x ω‖ ≤ M * (o.K * o.c) ^ k := by
  have hK : 0 ≤ o.K * o.c := mul_nonneg (zero_le_one.trans o.one_le_K) o.pos.le
  by_cases hω : ω ∈ o.cap
  · rw [amplitude,norm_smul,power_norm,Complex.norm_real,Real.norm_of_nonneg (o.mem_η ω).1]
    calc _ ≤ 1 * ((o.K * o.c) ^ k * M) := mul_le_mul (o.mem_η ω).2 (mul_le_mul
          (pow_le_pow_left₀ (norm_nonneg _) (o.bound_w x hx ω hω) k) (hM ω hω) (norm_nonneg _)
            (pow_nonneg hK k)) (by positivity) zero_le_one
      _ = _ := by ring
  · rw [amplitude,TransportCap.Datum.η_off hω,Complex.ofReal_zero,zero_smul,norm_zero]
    exact mul_nonneg h0 (pow_nonneg hK k)

theorem amplitude_borel (hH : o.Borel H) : StronglyMeasurable (amplitude o k H x) := by
  letI := FiniteDimensional.proper_rclike ℂ W
  have hw : Measurable (o.cap.restrict fun ω => o.w x ω) :=
    TransportCap.measurable_section o.borel_w hx
  have hh : Measurable (o.cap.restrict fun ω => H x ω) := TransportCap.measurable_section hH hx
  have h1 : Measurable (o.cap.restrict fun ω => power k (o.w x ω) (H x ω)) :=
    (power_continuous (W := W) k).measurable.comp (hw.prodMk hh)
  have h2 := TransportCap.extend_measurable o.cap_measurable h1
  have h3 : amplitude o k H x = fun ω =>
      (o.η ω : ℂ) • o.cap.indicator (fun ω => power k (o.w x ω) (H x ω)) ω := by
    funext ω
    by_cases hω : ω ∈ o.cap
    · rw [indicator_of_mem hω]
      rfl
    · rw [amplitude,TransportCap.Datum.η_off hω,Complex.ofReal_zero,zero_smul,zero_smul]
  rw [h3]
  exact ((Complex.measurable_ofReal.comp o.borel_η).smul h2).stronglyMeasurable

theorem phase_borel : Measurable (o.u x) := by
  have h : Measurable (univ.restrict fun ω => o.u x ω) :=
    TransportCap.measurable_section o.borel_u hx
  exact h.comp (measurable_id.subtype_mk (h := fun _ => mem_univ _))

variable {a : ℤ} (ha : a ∈ Icc (-2:ℤ) 1) (hH : o.Borel H) (hM : ∀ ω ∈ o.cap, ‖H x ω‖ ≤ M)
    (h0 : 0 ≤ M)
include ha hH hM h0

/-- At a point where the symbol is bounded by `M` in angle, the integral against the weighted
spectral datum converges absolutely, with the bound `M (K c_*)^k ‖H‖₁`. -/
theorem absolute :
    Integrable (Spectral.integrand (o.u x) (amplitude o k H x) (o.h a)) ∧
    ∫⁻ ξ, ‖Spectral.integrand (o.u x) (amplitude o k H x) (o.h a) ξ‖ₑ ≤
      ENNReal.ofReal (M * (o.K * o.c) ^ k) * ∫⁻ ξ, ‖o.h a ξ‖ₑ ∧
    ∫⁻ ξ, ‖o.h a ξ‖ₑ < ⊤ := by
  letI := FiniteDimensional.proper_rclike ℂ W
  have d := spectral_datum o.toDatum ha
  have hC := amplitude_le (k := k) o hx hM h0
  exact ⟨d.integrand_integrable (annulus_support _) (phase_borel o hx)
    (amplitude_borel o hx hH) hC,Spectral.Datum.absolute hC _ _,
      (d.integrable (annulus_support _)).2⟩

/-- The cap at such a point is the integral against the weighted spectral datum, and the iterated
integral in polar coordinates. -/
theorem cap_eq :
    o.signed a k H x = Spectral.synthesis (o.u x) (amplitude o k H x) (o.h a) ∧
    o.signed a k H x = ∫ ω : Sphere, ∫ r in Ioi (0:ℝ),
      (Complex.exp (Complex.I * ↑(r * o.u x ω)) * o.h a (r • (ω : Space)) * (r:ℂ) ^ 2) •
        amplitude o k H x ω ∂volume ∂σ := by
  letI := FiniteDimensional.proper_rclike ℂ W
  haveI : CompleteSpace (PiLp 2 fun _ : Fin k → Fin 3 => W) := FiniteDimensional.complete ℂ _
  have d := spectral_datum o.toDatum ha
  have hC := amplitude_le (k := k) o hx hM h0
  have h1 := d.synthesis_angular (annulus_support _) (phase_borel o hx)
    (amplitude_borel o hx hH) hC
  have h2 : o.signed a k H x = ∫ ω, Spectral.F (o.h a) (o.u x ω) ω • amplitude o k H x ω ∂σ := by
    rw [TransportCap.Operator.signed]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ω hω => ?_).trans
      (integral_congr_ae (.of_forall fun ω => ?_))
    · rw [TransportCap.Operator.integrand,TransportCap.Datum.η_off hω,Complex.ofReal_zero,
        zero_mul,zero_smul]
    · change ((o.η ω : ℂ) * o.F a ω (o.u x ω)) • _ = _
      rw [radial_eq,mul_comm,mul_smul]
      rfl
  refine ⟨h2.trans h1.symm,h2.trans (integral_congr_ae ?_)⟩
  filter_upwards [o.good_ae ha] with ω hω
  rw [Spectral.F_apply ((good_iff _ a ω).mp hω),integral_smul_const]

end Point

end Curvature.Aggregation.CapInputs
