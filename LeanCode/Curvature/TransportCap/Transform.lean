import Curvature.TransportCap.Radial

/-!
# Bounds for the radial transforms

Step 1 of Lemma `st:a17-transport-cap:coarea` and the radial assertions of Definition
`st:fm139-1:cap-data`. The transform of a radial datum is bounded pointwise and in `L²(ds)` by
its radial norm. Interpolation gives the exponents above two, and Hölder's inequality on a
bounded interval those below two.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.TransportCap

open Angular (Space Sphere σ)
open Atoms.FourierScale (kernel)
open Coarea.Polar (radial weight)
open Initial.Differentiate (unit unit_apply unit_measurable)
open Initial.RadialPlancherel (line line_data)

namespace Datum

variable (c : Datum) (a : ℤ) (ω : Sphere)

/-- The density `h_a(λω) λ²` of the radial transform. -/
def density (r : ℝ) : ℂ := c.h a (r • ω.val) * (r:ℂ) ^ 2

variable {c a ω}

theorem density_borel (c : Datum) (a : ℤ) :
    Measurable (Function.uncurry (c.density a)) := by
  have h : Continuous fun z : Sphere × ℝ => z.2 • z.1.val := by fun_prop
  exact ((c.h_borel a).comp h.measurable).mul
    ((Complex.measurable_ofReal.comp measurable_snd).pow_const 2)

theorem density_section (c : Datum) (a : ℤ) (ω : Sphere) : Measurable (c.density a ω) :=
  (c.density_borel a).of_uncurry_left

theorem density_off {r : ℝ} (hr : 0 < r) (hn : r ∉ c.annulus) : c.density a ω r = 0 := by
  rw [density,h_off (by rwa [ray_norm ω hr]),zero_mul]

theorem density_norm (r : ℝ) :
    ‖c.density a ω r‖ₑ = ENNReal.ofReal (r ^ 2) * ‖c.h a (r • ω.val)‖ₑ := by
  rw [density,enorm_mul,mul_comm,← ofReal_norm (((r:ℂ)) ^ 2),norm_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]

/-- `∫ λ² dλ ≤ 8Λ³/3` over the annulus. -/
theorem annulus_square (c : Datum) :
    ∫⁻ r in c.annulus, ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal (8 / 3 * c.Λ ^ 3) := by
  have hΛ := c.Λ_pos
  have hs : c.annulus ⊆ Icc 0 (2 * c.Λ) := Icc_subset_Icc_left (by positivity)
  refine (lintegral_mono_set hs).trans (le_of_eq ?_)
  have hi : IntegrableOn (fun r : ℝ => r ^ 2) (Icc 0 (2 * c.Λ)) :=
    (continuous_pow 2).continuousOn.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun r => sq_nonneg r),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by positivity),integral_pow]
  congr 1
  norm_num
  ring

theorem density_one : ∫⁻ r, ‖c.density a ω r‖ₑ ∂radial ≤
    ENNReal.ofReal (√(8 / 3) * c.Λ ^ (3 / 2 : ℝ)) * c.mass a ω ^ (1 / 2 : ℝ) := by
  have hΛ := c.Λ_pos
  rw [← half_line fun r hr hn => by rw [density_off hr hn,enorm_zero]]
  have hm : Measurable fun r : ℝ => ENNReal.ofReal r := ENNReal.measurable_ofReal
  have hh : Measurable fun r : ℝ => ‖c.h a (r • ω.val)‖ₑ :=
    ((c.h_borel a).comp (measurable_id.smul_const _)).enorm
  have he : ∫⁻ r in c.annulus, ‖c.density a ω r‖ₑ =
      ∫⁻ r in c.annulus, ((fun r => ENNReal.ofReal r) *
        fun r => ENNReal.ofReal r * ‖c.h a (r • ω.val)‖ₑ) r :=
    setLIntegral_congr_fun measurableSet_Icc fun r hr => by
      rw [density_norm,Pi.mul_apply,← mul_assoc,← ENNReal.ofReal_mul (annulus_pos hr).le,sq]
  rw [he]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two hm.aemeasurable
    (hm.mul hh).aemeasurable).trans ?_
  have h₁ : ∫⁻ r in c.annulus, ENNReal.ofReal r ^ (2:ℝ) ≤ ENNReal.ofReal (8 / 3 * c.Λ ^ 3) := by
    refine le_of_eq_of_le (setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_)
      c.annulus_square
    rw [ENNReal.rpow_two,ENNReal.ofReal_pow (annulus_pos hr).le]
  have h₂ : ∫⁻ r in c.annulus, (ENNReal.ofReal r * ‖c.h a (r • ω.val)‖ₑ) ^ (2:ℝ) =
      c.mass a ω :=
    setLIntegral_congr_fun measurableSet_Icc fun r hr => by
      rw [ENNReal.rpow_two,mul_pow,ENNReal.ofReal_pow (annulus_pos hr).le]
  refine mul_le_mul' ((ENNReal.rpow_le_rpow h₁ (by norm_num)).trans_eq ?_)
    (ENNReal.rpow_le_rpow h₂.le (by norm_num))
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    Real.mul_rpow (by norm_num) (by positivity),← Real.sqrt_eq_rpow,← Real.rpow_natCast,
    ← Real.rpow_mul hΛ.le]
  norm_num

theorem density_two : ∫⁻ r, ‖c.density a ω r‖ₑ ^ 2 ∂radial ≤
    ENNReal.ofReal ((2 * c.Λ) ^ 2) * c.mass a ω := by
  rw [← half_line fun r hr hn => by rw [density_off hr hn,enorm_zero,zero_pow two_ne_zero],
    mass,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
  rw [density_norm,mul_pow,sq (ENNReal.ofReal (r ^ 2)),mul_assoc]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (annulus_pos hr).le hr.2 2)) _

theorem F_line (hω : c.mass a ω < ⊤) : c.F a ω = line (c.density a ω) := by
  funext s
  rw [F,if_pos hω,Initial.RadialPlancherel.line_eq]
  have hs : c.annulus ⊆ Ioi 0 := fun r hr => annulus_pos hr
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hs
    fun r hr => ?_).symm
  exact mul_eq_zero_of_right _ (density_off hr.1 hr.2)

theorem F_bad (hω : ¬ c.mass a ω < ⊤) : c.F a ω = 0 := funext fun s => by rw [F,if_neg hω]; rfl

theorem J_good (hω : c.mass a ω < ⊤) : c.J a ω = c.mass a ω ^ (1 / 2 : ℝ) := if_pos hω

theorem J_lt (c : Datum) (a : ℤ) (ω : Sphere) : c.J a ω < ⊤ := by
  rw [J]
  split_ifs with h
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) h.ne
  · exact ENNReal.zero_lt_top

private theorem data (hω : c.mass a ω < ⊤) :
    (∀ s, Integrable (fun r => kernel r s * c.density a ω r) radial) ∧
    Continuous (line (c.density a ω)) ∧
    (∀ s, ‖line (c.density a ω) s‖ ≤ ∫ r, ‖c.density a ω r‖ ∂radial) ∧
    (∫⁻ s, ‖line (c.density a ω) s‖ₑ ^ 2) =
      ENNReal.ofReal (2 * π) * ∫⁻ r, ‖c.density a ω r‖ₑ ^ 2 ∂radial := by
  have h₀ : c.mass a ω ^ (1 / 2 : ℝ) < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hω.ne
  have h₁ : ∫⁻ r, ‖c.density a ω r‖ₑ ∂radial < ⊤ :=
    density_one.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₀)
  have h₂ : ∫⁻ r, ‖c.density a ω r‖ₑ ^ 2 ∂radial < ⊤ :=
    density_two.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω)
  exact line_data (c.density_section a ω) h₁ h₂

/-- On an admissible angle the radial integral converges absolutely at every level. -/
theorem F_integrable (hω : c.mass a ω < ⊤) (s : ℝ) : IntegrableOn
    (fun r : ℝ => Complex.exp (Complex.I * ↑(r * s)) * (c.h a (r • ω.val) * (r:ℂ) ^ 2))
    c.annulus := by
  have h := (data hω).1 s
  simp only [kernel,mul_comm _ Complex.I] at h
  exact h.mono_measure (Measure.restrict_mono (fun r hr => annulus_pos hr) le_rfl)

theorem F_continuous (c : Datum) (a : ℤ) (ω : Sphere) : Continuous (c.F a ω) := by
  by_cases hω : c.mass a ω < ⊤
  · rw [F_line hω]
    exact (data hω).2.1
  · rw [F_bad hω]
    exact continuous_const

/-- The pointwise bound of the radial transform by the radial norm. -/
theorem F_sup (c : Datum) (a : ℤ) (ω : Sphere) (s : ℝ) :
    ‖c.F a ω s‖ₑ ≤ ENNReal.ofReal (√(8 / 3) * c.Λ ^ (3 / 2 : ℝ)) * c.J a ω := by
  by_cases hω : c.mass a ω < ⊤
  · have hd : Integrable (c.density a ω) radial :=
      ⟨(c.density_section a ω).aestronglyMeasurable,
        density_one.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hω.ne))⟩
    have h := ENNReal.ofReal_le_ofReal ((data hω).2.2.1 s)
    rw [ofReal_norm,ofReal_integral_norm_eq_lintegral_enorm hd] at h
    rw [F_line hω,J_good hω]
    exact h.trans density_one
  · rw [F_bad hω,Pi.zero_apply,enorm_zero]
    exact zero_le

/-- The Plancherel bound of the radial transform. -/
theorem F_two (c : Datum) (a : ℤ) (ω : Sphere) :
    eLpNorm (c.F a ω) 2 volume ≤ ENNReal.ofReal (2 * √(2 * π) * c.Λ) * c.J a ω := by
  have hΛ := c.Λ_pos
  by_cases hω : c.mass a ω < ⊤
  · refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
    rw [Initial.RadialPlancherel.square,F_line hω,(data hω).2.2.2,mul_pow,J_good hω]
    refine (mul_le_mul_right density_two _).trans_eq ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.rpow_natCast,← ENNReal.rpow_mul,show (2 * √(2 * π) * c.Λ) ^ 2 =
        2 * π * (2 * c.Λ) ^ 2 by rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]; ring]
    norm_num
  · rw [F_bad hω,eLpNorm_zero]
    exact zero_le

attribute [local irreducible] density

/-- The radial transform is jointly Borel. -/
theorem F_borel (c : Datum) (a : ℤ) : Measurable (Function.uncurry (c.F a)) := by
  classical
  let G : (Sphere × ℝ) × ℝ → ℂ := fun z => if c.mass a z.1.1 < ⊤ then
    Complex.exp (Complex.I * ↑(z.2 * z.1.2)) * Function.uncurry (c.density a) (z.1.1,z.2) else 0
  have he : Continuous fun z : (Sphere × ℝ) × ℝ => Complex.exp (Complex.I * ↑(z.2 * z.1.2)) := by
    fun_prop
  have hd : Measurable fun z : (Sphere × ℝ) × ℝ => Function.uncurry (c.density a) (z.1.1,z.2) :=
    (c.density_borel a).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hG : Measurable G := Measurable.ite
    ((c.good_measurable a).preimage (measurable_fst.comp measurable_fst))
    (he.measurable.mul hd) measurable_const
  have h : Function.uncurry (c.F a) = fun z => ∫ r in c.annulus, G (z,r) := by
    funext z
    change c.F a z.1 z.2 = _
    by_cases hz : c.mass a z.1 < ⊤
    · rw [F,if_pos hz]
      refine integral_congr_ae (.of_forall fun r => ?_)
      simp only [G,if_pos hz,Function.uncurry]
      rw [density]
    · rw [F,if_neg hz,show (fun r => G (z,r)) = fun _ => 0 from funext fun r => if_neg hz,
        integral_zero]
  rw [h]
  exact (hG.stronglyMeasurable.integral_prod_right' (ν := volume.restrict c.annulus)).measurable

/-- The constant of the radial bounds. -/
def radialConstant : ℝ := 2 * √(2 * π)

theorem radialConstant_ge : √(8 / 3) ≤ radialConstant := by
  rw [radialConstant,show (2:ℝ) = √(2 ^ 2) from (Real.sqrt_sq two_pos.le).symm,
    ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [Real.sqrt_sq two_pos.le]
  linarith [Real.two_le_pi]

theorem radialConstant_pos : 0 < radialConstant := by
  unfold radialConstant
  positivity

private theorem power_bound {f : ℝ → ℂ} {q : ℝ} (hq : 2 ≤ q) {S : ℝ≥0∞} (hS : S ≠ ⊤)
    (hf : ∀ s, ‖f s‖ₑ ≤ S) :
    ∫⁻ s, ‖f s‖ₑ ^ q ≤ S ^ (q - 2) * ∫⁻ s, ‖f s‖ₑ ^ 2 := by
  have h0 := sub_nonneg.mpr hq
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg h0 hS)]
  refine lintegral_mono fun s => ?_
  calc ‖f s‖ₑ ^ q = ‖f s‖ₑ ^ (q - 2) * ‖f s‖ₑ ^ 2 := by
        rw [← ENNReal.rpow_two,← ENNReal.rpow_add_of_nonneg _ _ h0 zero_le_two,sub_add_cancel]
    _ ≤ _ := mul_le_mul_left (ENNReal.rpow_le_rpow (hf s) h0) _

/-- The radial bound in `L^q(ds)` for `2 ≤ q ≤ ∞`. -/
theorem F_bound (c : Datum) (a : ℤ) (ω : Sphere) {q : ℝ≥0∞} (hq : 2 ≤ q) :
    eLpNorm (c.F a ω) q volume ≤
      ENNReal.ofReal (radialConstant * c.Λ ^ (3 / 2 - 1 / q.toReal)) * c.J a ω := by
  have hΛ := c.Λ_pos
  have hC := radialConstant_pos
  have hs (s : ℝ) : ‖c.F a ω s‖ₑ ≤
      ENNReal.ofReal (radialConstant * c.Λ ^ (3 / 2 : ℝ)) * c.J a ω :=
    (c.F_sup a ω s).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right radialConstant_ge (by positivity))) _)
  rcases eq_or_ne q ⊤ with rfl | hq'
  · rw [ENNReal.toReal_top,div_zero,sub_zero,eLpNorm_exponent_top]
    exact essSup_le_of_ae_le _ (.of_forall hs)
  set p := q.toReal
  have hp : 2 ≤ p := by
    have := ENNReal.toReal_mono hq' hq
    rwa [ENNReal.toReal_ofNat] at this
  have hp0 : 0 < p := by linarith
  have hJ : c.J a ω = ENNReal.ofReal (c.J a ω).toReal :=
    (ENNReal.ofReal_toReal (c.J_lt a ω).ne).symm
  set j := (c.J a ω).toReal
  have hj : 0 ≤ j := ENNReal.toReal_nonneg
  have h₂ : ∫⁻ s, ‖c.F a ω s‖ₑ ^ 2 ≤ ENNReal.ofReal ((radialConstant * c.Λ * j) ^ 2) := by
    have h := c.F_two a ω
    rw [hJ,← ENNReal.ofReal_mul (by positivity)] at h
    rw [← Initial.RadialPlancherel.square,ENNReal.ofReal_pow (by unfold radialConstant; positivity)]
    exact pow_le_pow_left' h 2
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_two.trans_le hq).ne' hq',one_div,
    ENNReal.rpow_inv_le_iff hp0]
  refine (power_bound hp (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (c.J_lt a ω).ne) hs).trans ?_
  refine (mul_le_mul_right h₂ _).trans (le_of_eq ?_)
  rw [hJ,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.mpr hp),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e₁ : radialConstant * c.Λ ^ (3 / 2 : ℝ) * j = radialConstant * j * c.Λ ^ (3 / 2 : ℝ) := by
    ring
  have e₂ : radialConstant * c.Λ * j = radialConstant * j * c.Λ := by ring
  have e₃ : radialConstant * c.Λ ^ (3 / 2 - p⁻¹) * j =
      radialConstant * j * c.Λ ^ (3 / 2 - p⁻¹) := by ring
  have hx : 0 ≤ radialConstant * j := by positivity
  rw [e₁,e₂,e₃]
  generalize radialConstant * j = x at hx ⊢
  rw [Real.mul_rpow hx (by positivity),mul_pow,Real.mul_rpow hx (by positivity),
    ← Real.rpow_mul hΛ.le,← Real.rpow_mul hΛ.le,← Real.rpow_natCast x,← Real.rpow_natCast c.Λ,
    mul_mul_mul_comm,← Real.rpow_add_of_nonneg hx (sub_nonneg.mpr hp) (by positivity),
    ← Real.rpow_add hΛ]
  congr 2
  · push_cast
    ring
  · push_cast
    field_simp
    ring

/-- The radial bound in `L^q` of a bounded closed interval for `1 ≤ q ≤ 2`. -/
theorem F_interval (c : Datum) (a : ℤ) (ω : Sphere) {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≤ 2)
    {α β : ℝ} (hαβ : α ≤ β) :
    eLpNorm (c.F a ω) q (volume.restrict (Icc α β)) ≤ ENNReal.ofReal
      (radialConstant * c.Λ * (1 + (β - α)) ^ (1 / q.toReal - 1 / 2)) * c.J a ω := by
  have hΛ := c.Λ_pos
  have hC := radialConstant_pos
  have h0 : 0 ≤ β - α := sub_nonneg.mpr hαβ
  have hp : 0 ≤ 1 / q.toReal - 1 / 2 := by
    have h1 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne'
      (hq'.trans_lt ENNReal.ofNat_lt_top).ne
    have h2 := ENNReal.toReal_mono ENNReal.ofNat_ne_top hq'
    rw [ENNReal.toReal_ofNat] at h2
    exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (Icc α β)) hq'
    (c.F_continuous a ω).aestronglyMeasurable
  rw [ENNReal.toReal_ofNat,Measure.restrict_apply_univ,Real.volume_Icc] at h
  refine h.trans ((mul_le_mul' ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (c.F_two a ω)) (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (by linarith : β - α ≤ 1 + (β - α))) hp)).trans_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp,mul_right_comm,
    ← ENNReal.ofReal_mul (by positivity)]
  rfl

end Datum
end Curvature.TransportCap
