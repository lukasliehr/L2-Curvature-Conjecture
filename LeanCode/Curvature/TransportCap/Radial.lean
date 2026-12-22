import Curvature.Initial.Differentiate.Basic
import Curvature.Initial.RadialPlancherel.Line
import Curvature.TransportCap.Background

/-!
# The angular weight, the annular datum and its radial transforms

The angular part of Definition `st:fm139-1:cap-data` and step 1 of Lemma
`st:a17-transport-cap:coarea`. The radial transforms `F_a` are zero at the angles where the
radial datum is not square integrable. Polar coordinates show that these angles are null, and
the half-line Plancherel theorem bounds the transform by the radial norm `J_a`.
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

/-- The centre, the frequency, the angular weight and the annular datum. The representative of
the datum is Borel and vanishes at every point off the annulus. -/
structure Datum where
  ν : Sphere
  Λ : ℝ
  c : ℝ
  one_le : 1 ≤ Λ
  pos : 0 < c
  le_one : c ≤ 1
  η : Sphere → ℝ
  borel_η : Measurable η
  mem_η : ∀ ω, η ω ∈ Icc (0:ℝ) 1
  off_cap : ∀ ω ∉ closedBall ν (c / √Λ), η ω = 0
  h₀ : Space → ℂ
  borel_h : Measurable h₀
  square : MemLp h₀ 2 volume
  annular : ∀ ξ, ‖ξ‖ ∉ Icc (Λ / 2) (2 * Λ) → h₀ ξ = 0

namespace Datum

variable (c : Datum) (a : ℤ) (ω : Sphere)

/-- The chord radius `δ = c_* Λ^(-1/2)`. -/
def δ : ℝ := c.c / √c.Λ

/-- The cap `B_ν = {ω : |ω - ν| ≤ δ}`. -/
def cap : Set Sphere := closedBall c.ν c.δ

/-- The weighted mass `γ_ν`. The integrand is zero at the origin, where `h₀` vanishes. -/
def γ : ℝ := √(∫ ξ, c.η (unit ξ) * ‖c.h₀ ξ‖ ^ 2)

/-- The annulus of the radial variable. -/
def annulus : Set ℝ := Icc (c.Λ / 2) (2 * c.Λ)

/-- The datum `h_a(λω) = (λ/Λ)^a h₀(λω)`. -/
def h (ξ : Space) : ℂ := ((‖ξ‖ / c.Λ) ^ a : ℝ) * c.h₀ ξ

/-- The square integral of the radial datum for `λ² dλ`. -/
def mass : ℝ≥0∞ := ∫⁻ r in c.annulus, ENNReal.ofReal (r ^ 2) * ‖c.h a (r • ω.val)‖ₑ ^ 2

open Classical in
/-- The radial norm `J_a`, zero at the exceptional angles. -/
def J : ℝ≥0∞ := if c.mass a ω < ⊤ then c.mass a ω ^ (1 / 2 : ℝ) else 0

open Classical in
/-- The radial transform `F_a(s,ω)`, zero at the exceptional angles. -/
def F (s : ℝ) : ℂ := if c.mass a ω < ⊤ then
  ∫ r in c.annulus, Complex.exp (Complex.I * ↑(r * s)) * (c.h a (r • ω.val) * (r:ℂ) ^ 2) else 0

variable {c a ω}

theorem Λ_pos (c : Datum) : 0 < c.Λ := zero_lt_one.trans_le c.one_le

theorem δ_pos (c : Datum) : 0 < c.δ := div_pos c.pos (Real.sqrt_pos.mpr c.Λ_pos)

theorem δ_le (c : Datum) : c.δ ≤ 1 := by
  rw [δ,div_le_one (Real.sqrt_pos.mpr c.Λ_pos)]
  exact c.le_one.trans (Real.one_le_sqrt.mpr c.one_le)

theorem δ_eq (c : Datum) : c.δ = c.c * c.Λ ^ (-(1:ℝ) / 2) := by
  rw [δ,div_eq_mul_inv,Real.sqrt_eq_rpow,← Real.rpow_neg c.Λ_pos.le,neg_div]

theorem cap_measurable (c : Datum) : MeasurableSet c.cap := isClosed_closedBall.measurableSet

theorem η_off (h : ω ∉ c.cap) : c.η ω = 0 := c.off_cap ω h

theorem cap_area (c : Datum) : σ c.cap = ENNReal.ofReal (π * c.δ ^ 2) := by
  have h := Background.cap c.ν ⟨c.δ_pos.le,c.δ_le.trans one_le_two⟩
  exact h

theorem annulus_pos {r : ℝ} (hr : r ∈ c.annulus) : 0 < r :=
  (half_pos c.Λ_pos).trans_le hr.1

theorem h_borel (c : Datum) (a : ℤ) : Measurable (c.h a) := by
  have hz : Measurable fun ξ : Space => (‖ξ‖ / c.Λ) ^ a := by
    rcases a with n | n
    · simpa only [Int.ofNat_eq_natCast,zpow_natCast] using
        (measurable_norm.div_const c.Λ).pow_const n
    · simp only [zpow_negSucc]
      exact ((measurable_norm.div_const c.Λ).pow_const (n + 1)).inv
  exact (Complex.measurable_ofReal.comp hz).mul c.borel_h

theorem h_off {ξ : Space} (hξ : ‖ξ‖ ∉ c.annulus) : c.h a ξ = 0 := by
  rw [h,c.annular ξ hξ,mul_zero]

theorem ray_norm (ω : Sphere) {r : ℝ} (hr : 0 < r) : ‖r • ω.val‖ = r := by
  rw [norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_of_nonneg hr.le]

theorem unit_ray (ω : Sphere) {r : ℝ} (hr : 0 < r) : unit (r • ω.val) = ω := by
  have h0 : r • ω.val ≠ 0 := norm_pos_iff.mp ((ray_norm ω hr).symm ▸ hr)
  refine Subtype.ext ?_
  rw [unit_apply h0,ray_norm ω hr,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

/-- The four powers are at most four on the annulus. -/
theorem h_le (ha : a ∈ Icc (-2:ℤ) 1) (ξ : Space) : ‖c.h a ξ‖ ≤ 4 * ‖c.h₀ ξ‖ := by
  by_cases hξ : ‖ξ‖ ∈ c.annulus
  · rw [h,norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hx : ‖ξ‖ / c.Λ ∈ Icc (1 / 2 : ℝ) 2 := by
      have h1 := hξ.1
      have h2 := hξ.2
      constructor
      · rw [le_div_iff₀ c.Λ_pos]
        linarith
      · rwa [div_le_iff₀ c.Λ_pos]
    set x := ‖ξ‖ / c.Λ
    have hp : 0 < x := by linarith [hx.1]
    have hi : x⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hp two_pos]
      linarith [hx.1]
    rw [Complex.norm_real,Real.norm_of_nonneg (zpow_nonneg hp.le _)]
    obtain ⟨h1,h2⟩ := ha
    interval_cases a
    · rw [show (-2:ℤ) = -((2:ℕ):ℤ) from rfl,zpow_neg,zpow_natCast,← inv_pow]
      nlinarith [inv_pos.mpr hp]
    · rw [zpow_neg_one]
      linarith
    · rw [zpow_zero]
      norm_num
    · rw [zpow_one]
      linarith [hx.2]
  · rw [h_off hξ,norm_zero]
    positivity

section Polar

/-- An integrand supported in the annulus can be integrated over the half-line. -/
theorem half_line {g : ℝ → ℝ≥0∞} (hg : ∀ r, 0 < r → r ∉ c.annulus → g r = 0) :
    ∫⁻ r in c.annulus, g r = ∫⁻ r, g r ∂radial := by
  have hs : c.annulus ⊆ Ioi 0 := fun r hr => annulus_pos hr
  calc ∫⁻ r in c.annulus, g r = ∫⁻ r in c.annulus ∩ Ioi 0, g r := by rw [inter_eq_left.mpr hs]
    _ = ∫⁻ r in Ioi 0, c.annulus.indicator g r := (setLIntegral_indicator measurableSet_Icc g).symm
    _ = _ := setLIntegral_congr_fun measurableSet_Ioi fun r hr => by
      by_cases hn : r ∈ c.annulus
      · exact indicator_of_mem hn _
      · rw [indicator_of_notMem hn,hg r hr hn]

theorem mass_eq (c : Datum) (a : ℤ) (ω : Sphere) :
    c.mass a ω = ∫⁻ r, weight (fun ξ => ‖c.h a ξ‖ₑ ^ 2) (r,ω) ∂radial :=
  half_line fun r hr hn => by
    rw [h_off (by rwa [ray_norm ω hr]),enorm_zero,zero_pow two_ne_zero,mul_zero]

theorem mass_borel (c : Datum) (a : ℤ) : Measurable (c.mass a) := by
  rw [funext (c.mass_eq a)]
  exact (Coarea.Polar.polar_nonneg ((c.h_borel a).enorm.pow_const 2)).2.2.2

theorem good_measurable (c : Datum) (a : ℤ) : MeasurableSet {ω | c.mass a ω < ⊤} :=
  measurableSet_lt (c.mass_borel a) measurable_const

theorem J_borel (c : Datum) (a : ℤ) : Measurable (c.J a) :=
  Measurable.ite (c.good_measurable a) ((c.mass_borel a).pow_const _) measurable_const

theorem J_sq_le (c : Datum) (a : ℤ) (ω : Sphere) : c.J a ω ^ 2 ≤ c.mass a ω := by
  rw [J]
  split_ifs
  · rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  · simp

/-- `∫ |h_a|² ≤ 16 ∫ |h₀|²`, with any Borel weight. -/
theorem weighted_mass (ha : a ∈ Icc (-2:ℤ) 1) {g : Sphere → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g ω * c.mass a ω ∂σ ≤ 16 * ∫⁻ ξ, g (unit ξ) * ‖c.h₀ ξ‖ₑ ^ 2 := by
  let f := fun ξ : Space => g (unit ξ) * ‖c.h a ξ‖ₑ ^ 2
  have hf : Measurable f :=
    (hg.comp unit_measurable).mul ((c.h_borel a).enorm.pow_const 2)
  have he : ∫⁻ ω, g ω * c.mass a ω ∂σ = ∫⁻ ξ, f ξ := by
    rw [(Coarea.Polar.polar_nonneg hf).2.1]
    refine lintegral_congr fun ω => ?_
    have hw : Measurable fun r => weight (fun ξ => ‖c.h a ξ‖ₑ ^ 2) (r,ω) :=
      (Coarea.Polar.measurable_weight ((c.h_borel a).enorm.pow_const 2)).comp
        (measurable_id.prodMk measurable_const)
    rw [c.mass_eq]
    refine (lintegral_const_mul _ hw).symm.trans ?_
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    change g ω * (_ * _) = _ * (g (unit (r • ω.val)) * _)
    rw [unit_ray ω hr]
    ring
  have hm : Measurable fun ξ => g (unit ξ) * ‖c.h₀ ξ‖ₑ ^ 2 :=
    (hg.comp unit_measurable).mul (c.borel_h.enorm.pow_const 2)
  rw [he,← lintegral_const_mul _ hm]
  refine lintegral_mono fun ξ => ?_
  have hb : ‖c.h a ξ‖ₑ ≤ 4 * ‖c.h₀ ξ‖ₑ := by
    have := ENNReal.ofReal_le_ofReal (h_le (c := c) ha ξ)
    rwa [ENNReal.ofReal_mul (by norm_num),ofReal_norm,ofReal_norm,ENNReal.ofReal_ofNat] at this
  calc g (unit ξ) * ‖c.h a ξ‖ₑ ^ 2 ≤ g (unit ξ) * (4 * ‖c.h₀ ξ‖ₑ) ^ 2 := by gcongr
    _ = 16 * (g (unit ξ) * ‖c.h₀ ξ‖ₑ ^ 2) := by ring

theorem square_lt (c : Datum) : ∫⁻ ξ, ‖c.h₀ ξ‖ₑ ^ 2 < ⊤ :=
  (Initial.RadialPlancherel.mem_two c.borel_h).mp c.square

/-- The exceptional angles are null. -/
theorem good_ae (ha : a ∈ Icc (-2:ℤ) 1) : ∀ᵐ ω ∂σ, c.mass a ω < ⊤ := by
  refine ae_lt_top (c.mass_borel a) (ne_of_lt ?_)
  have h := weighted_mass (c := c) ha (g := fun _ => 1) measurable_const
  simp only [one_mul] at h
  exact h.trans_lt (ENNReal.mul_lt_top (by norm_num) c.square_lt)

theorem γ_nonneg (c : Datum) : 0 ≤ c.γ := Real.sqrt_nonneg _

theorem γ_sq (c : Datum) :
    ENNReal.ofReal (c.γ ^ 2) = ∫⁻ ξ, ENNReal.ofReal (c.η (unit ξ)) * ‖c.h₀ ξ‖ₑ ^ 2 := by
  have h0 (ξ : Space) : 0 ≤ c.η (unit ξ) * ‖c.h₀ ξ‖ ^ 2 :=
    mul_nonneg (c.mem_η _).1 (sq_nonneg _)
  have hm : Measurable fun ξ => c.η (unit ξ) * ‖c.h₀ ξ‖ ^ 2 :=
    (c.borel_η.comp unit_measurable).mul (c.borel_h.norm.pow_const 2)
  have he (ξ : Space) : ENNReal.ofReal (c.η (unit ξ) * ‖c.h₀ ξ‖ ^ 2) =
      ENNReal.ofReal (c.η (unit ξ)) * ‖c.h₀ ξ‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_mul (c.mem_η _).1,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  have hi : Integrable fun ξ => c.η (unit ξ) * ‖c.h₀ ξ‖ ^ 2 := by
    refine ⟨hm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall h0)]
    refine (lintegral_mono fun ξ => ?_).trans_lt c.square_lt
    rw [he]
    exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (c.mem_η _).2)
  rw [γ,Real.sq_sqrt (integral_nonneg h0),ofReal_integral_eq_lintegral_ofReal hi (.of_forall h0)]
  exact lintegral_congr he

/-- `∫ η J_a² ≤ 16 γ²`. -/
theorem J_square (ha : a ∈ Icc (-2:ℤ) 1) :
    ∫⁻ ω, ENNReal.ofReal (c.η ω) * c.J a ω ^ 2 ∂σ ≤ 16 * ENNReal.ofReal (c.γ ^ 2) := by
  rw [γ_sq]
  exact (lintegral_mono fun ω => mul_le_mul_right (c.J_sq_le a ω) _).trans
    (weighted_mass ha c.borel_η.ennreal_ofReal)

/-- `∫ η J_a ≤ 4 √π δ γ`. -/
theorem J_mean (ha : a ∈ Icc (-2:ℤ) 1) :
    ∫⁻ ω in c.cap, ENNReal.ofReal (c.η ω) * c.J a ω ∂σ ≤
      ENNReal.ofReal (4 * √π * c.δ * c.γ) := by
  let r := fun ω => ENNReal.ofReal (c.η ω) ^ (1 / 2 : ℝ)
  have hr : Measurable r := c.borel_η.ennreal_ofReal.pow_const _
  have hs (ω : Sphere) : r ω ^ (2:ℝ) = ENNReal.ofReal (c.η ω) := by
    rw [← ENNReal.rpow_mul]
    norm_num
  have hs' (ω : Sphere) : r ω * r ω = ENNReal.ofReal (c.η ω) := by
    rw [← hs,ENNReal.rpow_two,sq]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (σ.restrict c.cap) Real.HolderConjugate.two_two
    hr.aemeasurable (hr.mul (c.J_borel a)).aemeasurable
  have h₁ : ∫⁻ ω in c.cap, r ω ^ (2:ℝ) ∂σ ≤ ENNReal.ofReal (π * c.δ ^ 2) := by
    simp only [hs]
    refine (lintegral_mono fun ω => ENNReal.ofReal_le_one.mpr (c.mem_η ω).2).trans_eq ?_
    rw [lintegral_one,Measure.restrict_apply_univ,cap_area]
  have h₂ : ∫⁻ ω in c.cap, (r * c.J a) ω ^ (2:ℝ) ∂σ ≤ ENNReal.ofReal ((4 * c.γ) ^ 2) := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    have he : ENNReal.ofReal ((4 * c.γ) ^ 2) = 16 * ENNReal.ofReal (c.γ ^ 2) := by
      rw [mul_pow,ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [he]
    refine (lintegral_mono fun ω => le_of_eq ?_).trans (J_square (c := c) ha)
    rw [Pi.mul_apply,ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,hs,ENNReal.rpow_two]
  have hl : ∫⁻ ω in c.cap, (r * (r * c.J a)) ω ∂σ =
      ∫⁻ ω in c.cap, ENNReal.ofReal (c.η ω) * c.J a ω ∂σ :=
    lintegral_congr fun ω => by rw [Pi.mul_apply,Pi.mul_apply,← mul_assoc,hs']
  rw [← hl]
  refine h.trans ((mul_le_mul' (ENNReal.rpow_le_rpow h₁ (by norm_num))
    (ENNReal.rpow_le_rpow h₂ (by norm_num))).trans_eq ?_)
  have hγ := c.γ_nonneg
  have hδ := c.δ_pos.le
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity),← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,
    Real.sqrt_mul Real.pi_pos.le,Real.sqrt_sq hδ,Real.sqrt_sq (by positivity)]
  congr 1
  ring

end Polar

end Datum
end Curvature.TransportCap
