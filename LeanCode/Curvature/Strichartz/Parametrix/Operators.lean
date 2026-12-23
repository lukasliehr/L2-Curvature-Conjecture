import Curvature.Initial.Differentiate.Measure
import Curvature.Initial.RowRadial.Substitution
import Curvature.Measure.Coarea.Polar
import Curvature.Strichartz.Parametrix.Pieces

/-!
# Oscillatory integrals with a phase and an amplitude

Definition `st:strichartz:setting` (4), (5). For a continuous amplitude `a` on `X × S²` and an
integrable `h` the function `A_a h(x) = ∫ e^{iλu(x,ω)} a(x,ω) h(ξ) dξ` is `phaseIntegral u a h`,
with integrand zero at the origin. It is continuous, does not depend on the representative of `h`
and is the iterated integral in polar coordinates. At the frequency `2^j` the operator is composed
with a radial cutoff.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology ENNReal
noncomputable section

namespace Curvature.Strichartz

open Sobolev (Domain)
open Angular (Sphere σ)
open Coarea.Polar (radial weighted BorelSections)
open Initial.Differentiate (unit)
open Restart.Completed.Annular (integrand phaseIntegral waveIntegral waveIntegral_eq)

section Operators

variable {X : Type*} {u : X × Sphere → ℝ} {a : X × Sphere → ℂ} {h h' : Domain 3 → ℂ} {x : X}

/-- The pointwise supremum of the amplitude, with values in `[0,∞]`. -/
def supNorm (a : X × Sphere → ℂ) : ℝ≥0∞ := ⨆ w, ‖a w‖ₑ

theorem supNorm_le_iff {K : ℝ} (hK : 0 ≤ K) :
    supNorm a ≤ ENNReal.ofReal K ↔ ∀ w, ‖a w‖ ≤ K := by
  rw [supNorm,iSup_le_iff]
  refine forall_congr' fun w => ?_
  rw [← ofReal_norm,ENNReal.ofReal_le_ofReal_iff hK]

/-- The operator depends only on the class of `h`. -/
theorem phaseIntegral_congr (he : h =ᵐ[volume] h') :
    phaseIntegral u a h = phaseIntegral u a h' := by
  funext x
  refine integral_congr_ae (he.mono fun ξ hξ => ?_)
  simp only [integrand,hξ]

theorem integrand_norm_le {K : ℝ} (hK : ∀ θ, ‖a (x,θ)‖ ≤ K) (ξ : Domain 3) :
    ‖integrand u a h x ξ‖ ≤ K * ‖h ξ‖ := by
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK (unit ξ))
  rw [integrand]
  split_ifs with hξ
  · rw [norm_zero]
    positivity
  · rw [norm_mul,norm_mul,mul_assoc Complex.I,← Complex.ofReal_mul,Complex.norm_exp_I_mul_ofReal,
      one_mul]
    exact mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _)

theorem integrand_measurable (hu : Continuous fun θ => u (x,θ)) (ha : Continuous fun θ => a (x,θ))
    (hh : Measurable h) : Measurable (integrand u a h x) :=
  Initial.Differentiate.integrand_measurable (p := fun w => u (x,w.2)) (b := fun w => a (x,w.2))
    (hu.comp continuous_snd).measurable (ha.comp continuous_snd).measurable hh 0

theorem integrand_aemeasurable (hu : Continuous fun θ => u (x,θ))
    (ha : Continuous fun θ => a (x,θ)) (hh : AEStronglyMeasurable h volume) :
    AEStronglyMeasurable (integrand u a h x) volume :=
  (integrand_measurable hu ha hh.stronglyMeasurable_mk.measurable).aestronglyMeasurable.congr
    (hh.ae_eq_mk.mono fun ξ hξ => by simp only [integrand,hξ])

/-- The integral converges absolutely at every point. -/
theorem integrand_integrable (hu : Continuous fun θ => u (x,θ)) (ha : Continuous fun θ => a (x,θ))
    (hh : Integrable h) : Integrable (integrand u a h x) := by
  obtain ⟨K,hK⟩ := (isCompact_univ (X := Sphere)).exists_bound_of_continuousOn ha.continuousOn
  exact (hh.norm.const_mul K).mono' (integrand_aemeasurable hu ha hh.1)
    (.of_forall fun ξ => integrand_norm_le (fun θ => hK θ trivial) ξ)

/-- A pointwise bound by the supremum of the amplitude. -/
theorem phaseIntegral_norm_le {K : ℝ} (hK : ∀ θ, ‖a (x,θ)‖ ≤ K) (hh : Integrable h) :
    ‖phaseIntegral u a h x‖ ≤ K * ∫ ξ, ‖h ξ‖ := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hh.norm.const_mul K)
    (.of_forall fun ξ => integrand_norm_le hK ξ)

/-- The function `A_a h` is continuous for every integrable `h`. -/
theorem phaseIntegral_continuous [TopologicalSpace X] [FirstCountableTopology X]
    (hu : Continuous u) (ha : Continuous a) (hh : Integrable h) :
    Continuous (phaseIntegral u a h) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hx (y : X) : Continuous fun θ : Sphere => (y,θ) := continuous_const.prodMk continuous_id
  obtain ⟨K,hK⟩ := (isCompact_univ (X := Sphere)).exists_bound_of_continuousOn
    (ha.comp (hx x)).continuousOn
  have hU : ∀ᶠ y in 𝓝 x, ∀ θ ∈ (univ : Set Sphere), ‖a (y,θ)‖ < K + 1 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun θ _ => ?_
    exact (ha.norm.tendsto (x,θ)).eventually_lt_const
      ((hK θ trivial).trans_lt (lt_add_one K))
  refine continuousAt_of_dominated (bound := fun ξ => (K + 1) * ‖h ξ‖)
    (.of_forall fun y => integrand_aemeasurable (hu.comp (hx y)) (ha.comp (hx y)) hh.1)
    (hU.mono fun y hy => .of_forall fun ξ => integrand_norm_le (fun θ => (hy θ trivial).le) ξ)
    (hh.norm.const_mul _) (.of_forall fun ξ => ?_)
  have hy : Continuous fun y : X => (y,unit ξ) := continuous_id.prodMk continuous_const
  unfold integrand
  split_ifs with hξ
  · exact continuousAt_const
  · exact ((((continuous_const.mul (Complex.continuous_ofReal.comp (hu.comp hy))).cexp).mul
      (ha.comp hy)).mul continuous_const).continuousAt

/-- The integrand on the ray in the direction `θ`. -/
def ray (u : X × Sphere → ℝ) (a : X × Sphere → ℂ) (h : Domain 3 → ℂ) (x : X) (θ : Sphere)
    (r : ℝ) : ℂ :=
  Complex.exp (Complex.I * (r:ℂ) * (u (x,θ) : ℂ)) * a (x,θ) * h (r • θ.val) * (r:ℂ) ^ 2

theorem weighted_integrand {r : ℝ} (hr : 0 < r) (θ : Sphere) :
    weighted (integrand u a h x) (r,θ) = ray u a h x θ r := by
  have h₁ : ‖θ.val‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have h₂ : r • θ.val ≠ 0 := smul_ne_zero hr.ne' (norm_ne_zero_iff.mp (h₁ ▸ one_ne_zero))
  rw [weighted,integrand,if_neg h₂,Initial.RowRadial.unit_ray θ hr,norm_smul,h₁,mul_one,
    Real.norm_of_nonneg hr.le,ray,Complex.real_smul,mul_comm,Complex.ofReal_pow]

/-- The iterated integral in polar coordinates. The radial integrals converge for almost every
direction and are zero in the exceptional directions. -/
theorem phaseIntegral_polar (hu : Continuous fun θ => u (x,θ)) (ha : Continuous fun θ => a (x,θ))
    (hm : Measurable h) (hh : Integrable h) :
    phaseIntegral u a h x = ∫ θ, (∫ r in Ioi (0:ℝ), ray u a h x θ r) ∂σ ∧
      BorelSections σ radial (weighted (integrand u a h x) ∘ Prod.swap) := by
  obtain ⟨-,h₁,-,h₂⟩ := Coarea.Polar.polar_complex (integrand_measurable hu ha hm)
    (integrand_integrable hu ha hh)
  refine ⟨h₁.trans (integral_congr_ae (.of_forall fun θ => ?_)),h₂⟩
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr => weighted_integrand hr θ

end Operators

/-- An auxiliary cutoff `κ̃` with support in `(1/4,4)` and value one on `[1/2,2]`. -/
structure Auxiliary (κ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ κ
  support : tsupport κ ⊆ Ioo (1/4) 4
  range : ∀ r, κ r ∈ Icc (0:ℝ) 1
  one : ∀ r ∈ Icc (1/2:ℝ) 2, κ r = 1

/-- The product of two smooth transitions is an admissible cutoff. -/
theorem exists_auxiliary : ∃ κ, Auxiliary κ := by
  refine ⟨fun r => Real.smoothTransition (8*r-3) * Real.smoothTransition (5-2*r),
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))),
    ?_,fun r => ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩,fun r hr => ?_⟩
  · refine (closure_minimal (fun r hr => ?_) isClosed_Icc).trans
      (show Icc (3/8:ℝ) (5/2) ⊆ Ioo (1/4) 4 from Icc_subset_Ioo (by norm_num) (by norm_num))
    by_contra hc
    refine hr ?_
    rcases not_and_or.mp hc with hc | hc
    · exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos (by linarith)) _
    · exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos (by linarith))
  · rw [Real.smoothTransition.one_of_one_le (by linarith [hr.1]),
      Real.smoothTransition.one_of_one_le (by linarith [hr.2]),one_mul]

namespace Auxiliary

variable {κ : ℝ → ℝ} (K : Auxiliary κ)

/-- The cutoffs `κ_m(r) = r^m κ̃(r)`. -/
def power (κ : ℝ → ℝ) (m : ℕ) (r : ℝ) : ℝ := r ^ m * κ r

include K in
theorem zero {r : ℝ} (hr : r ∉ Ioo (1/4:ℝ) 4) : κ r = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hr (K.support h)

include K in
theorem power_bound (m : ℕ) (r : ℝ) : |power κ m r| ≤ 4 ^ m := by
  by_cases hr : r ∈ Ioo (1/4:ℝ) 4
  · have h₀ : 0 ≤ r := by linarith [hr.1]
    rw [power,abs_mul,abs_of_nonneg (pow_nonneg h₀ m),abs_of_nonneg (K.range r).1]
    exact (mul_le_of_le_one_right (pow_nonneg h₀ m) (K.range r).2).trans
      (pow_le_pow_left₀ h₀ hr.2.le m)
  · rw [power,K.zero hr,mul_zero,abs_zero]
    positivity

include K in
/-- The powers of the frequency on a band piece, `λ^m f_j = 2^{mj} κ_m(2^{-j}λ) f_j`. -/
theorem power_piece (P : Profile) (f : Domain 3 → ℂ) (j : ℤ) (m : ℕ) (ξ : Domain 3) :
    (‖ξ‖:ℂ) ^ m * P.piece f j ξ =
      ((2:ℝ) ^ ((m:ℤ) * j) * power κ m ((2:ℝ) ^ (-j) * ‖ξ‖) : ℝ) * P.piece f j ξ := by
  by_cases hr : (2:ℝ) ^ (-j) * ‖ξ‖ ∈ Icc (1/2:ℝ) 2
  · congr 1
    rw [power,K.one _ hr,mul_one,mul_pow,← mul_assoc,← zpow_natCast ((2:ℝ) ^ (-j)) m,← zpow_mul,
      ← zpow_add₀ two_ne_zero,show (m:ℤ) * j + -j * m = 0 by ring,zpow_zero,one_mul,
      Complex.ofReal_pow]
  · have hz : P.piece f j ξ = 0 := by
      have hb : P.scaled j ‖ξ‖ = 0 := by
        rcases not_and_or.mp hr with hr | hr
        · exact P.band_low (not_le.mp hr).le
        · exact P.band_high (not_le.mp hr).le
      rw [Profile.piece,hb,Complex.ofReal_zero,zero_mul]
    rw [hz,mul_zero,mul_zero]

end Auxiliary

section Frequency

variable {X : Type*}

/-- The multiplier `κ(2^{-j}|ξ|)`. -/
def dilated (κ : ℝ → ℂ) (j : ℤ) (h : Domain 3 → ℂ) (ξ : Domain 3) : ℂ :=
  κ ((2:ℝ) ^ (-j) * ‖ξ‖) * h ξ

/-- The operators `V^a_{j,κ}` at the frequency `2^j`, evaluated on spacetime. -/
def frequencyOperator (u : X × Sphere → ℝ) (a : X × Sphere → ℂ) (κ : ℝ → ℂ) (j : ℤ)
    (h : Domain 3 → ℂ) : X → ℂ := phaseIntegral u a (dilated κ j h)

/-- A cutoff with compact support in the open half-line gives an annular class. -/
theorem dilated_annular {κ : ℝ → ℂ} (hκ : Continuous κ) (hs : HasCompactSupport κ)
    (h₀ : tsupport κ ⊆ Ioi 0) (j : ℤ) {h : Domain 3 → ℂ} (hh : MemLp h 2 volume) :
    Annular (dilated κ j h) := by
  obtain ⟨C,hC⟩ := hκ.bounded_above_of_compact_support hs
  obtain ⟨r₁,r₂,hr₁,hr₂,hr⟩ : ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ tsupport κ ⊆ Icc r₁ r₂ := by
    rcases (tsupport κ).eq_empty_or_nonempty with he | hn
    · exact ⟨1,2,one_pos,one_lt_two,he ▸ empty_subset _⟩
    · obtain ⟨p,hp,hp'⟩ := hs.isCompact.exists_isLeast hn
      obtain ⟨q,hq,hq'⟩ := hs.isCompact.exists_isGreatest hn
      have h₁ : 0 < p := h₀ hp
      have h₂ : p ≤ q := hp' hq
      exact ⟨p/2,2*q,by positivity,by linarith,fun r hr =>
        ⟨by linarith [hp' hr],by linarith [hq' hr]⟩⟩
  have hj : (0:ℝ) < 2 ^ j := zpow_pos two_pos j
  have hm : Continuous fun ξ : Domain 3 => κ ((2:ℝ) ^ (-j) * ‖ξ‖) :=
    hκ.comp (continuous_const.mul continuous_norm)
  refine .of_memLp (hh.of_le_mul (hm.aestronglyMeasurable.mul hh.1) (.of_forall fun ξ =>
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))))
    (mul_pos hj hr₁) (mul_lt_mul_of_pos_left hr₂ hj) fun ξ hξ => ?_
  have hz : κ ((2:ℝ) ^ (-j) * ‖ξ‖) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hc => hξ ?_
    have := hr hc
    rw [zpow_neg,inv_mul_eq_div] at this
    exact ⟨(le_div_iff₀' hj).mp this.1,(div_le_iff₀' hj).mp this.2⟩
  rw [dilated,hz,zero_mul]

/-- The operators at a fixed frequency are defined on all of `L²` and have continuous values. -/
theorem frequencyOperator_continuous [TopologicalSpace X] [FirstCountableTopology X]
    {u : X × Sphere → ℝ} {a : X × Sphere → ℂ} (hu : Continuous u) (ha : Continuous a)
    {κ : ℝ → ℂ} (hκ : Continuous κ) (hs : HasCompactSupport κ) (h₀ : tsupport κ ⊆ Ioi 0) (j : ℤ)
    {h : Domain 3 → ℂ} (hh : MemLp h 2 volume) : Continuous (frequencyOperator u a κ j h) :=
  phaseIntegral_continuous hu ha (dilated_annular hκ hs h₀ j hh).integrable

end Frequency
end Curvature.Strichartz
