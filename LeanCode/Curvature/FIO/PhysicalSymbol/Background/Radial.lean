import Curvature.FIO.PhysicalSymbol.Background.Integration
import Curvature.Initial.Differentiate.Basic
import Curvature.Initial.RadialPlancherel.Linearity

/-!
# Radial profiles of annular data

Remark `st:error:physical-symbol:background`, item (22). The datum is a Borel function in `L²(ℝ³)`
that vanishes off the cone over an angular set between the radii `a` and `A`. For every bounded
Borel multiplier `m` on `[a,A]` the radial transform `F_m` is set to zero on one exceptional set of
directions, namely where the radial square integral of the datum is infinite. This set does not
depend on `m`. The identity follows from the one-dimensional Plancherel theorem on each remaining
ray and from polar integration.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.FIO.PhysicalSymbol.Background

open Angular (Space Sphere σ)
open Coarea.Polar (radial weight polar_nonneg)
open Initial.RadialPlancherel (line line_plancherel mem_two)
open Initial.Differentiate (unit unit_apply unit_measurable)
open Atoms.FourierScale (kernel)

/-- Item (22), the phase factor has length one. -/
theorem phase_norm (s : ℝ) : ‖Complex.exp ((s:ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I s

/-- The set `{λω : ω ∈ E, a ≤ λ ≤ A}`. -/
def annularCone (E : Set Sphere) (a A : ℝ) : Set Space :=
  {ξ | ∃ r ∈ Icc a A, ∃ w ∈ E, ξ = r • (w : Space)}

/-- The integral `∫_a^A |h(λω)|² λ² dλ`. -/
def rayEnergy (a A : ℝ) (h : Space → ℂ) (w : Sphere) : ℝ≥0∞ :=
  ∫⁻ r in Icc a A, ‖h (r • (w : Space))‖ₑ^2 * ENNReal.ofReal (r^2)

/-- The directions of infinite radial energy, where the transform is set to zero. -/
def badAngles (a A : ℝ) (h : Space → ℂ) : Set Sphere := {w | rayEnergy a A h w = ⊤}

variable {a A : ℝ}

/-- The extension of a multiplier on `[a,A]` by zero. -/
def zeroExtend (m : Icc a A → ℂ) : ℝ → ℂ := Function.extend Subtype.val m fun _ => 0

/-- The radial input `m(λ) h(λω) λ²`, with `m` extended by zero. -/
def radialInput (m : Icc a A → ℂ) (h : Space → ℂ) (w : Sphere) (r : ℝ) : ℂ :=
  zeroExtend m r * h (r • (w : Space)) * (r:ℂ)^2

open scoped Classical in
/-- The transform `F_m(s,ω) = ∫_a^A e^{iλs} m(λ) h(λω) λ² dλ`, with the value zero for all `s`
at the directions of infinite radial energy. -/
def radialTransform (m : Icc a A → ℂ) (h : Space → ℂ) (s : ℝ) (w : Sphere) : ℂ :=
  if w ∈ badAngles a A h then 0 else
    ∫ r : Icc a A, Complex.exp (Complex.I * (r:ℝ) * s) * m r * h ((r:ℝ) • (w : Space)) *
      ((r:ℝ):ℂ)^2 ∂volume.comap Subtype.val

theorem zeroExtend_of_mem (m : Icc a A → ℂ) (r : Icc a A) : zeroExtend m r = m r :=
  Subtype.val_injective.extend_apply _ _ _

theorem zeroExtend_of_notMem (m : Icc a A → ℂ) {r : ℝ} (hr : r ∉ Icc a A) : zeroExtend m r = 0 :=
  Function.extend_apply' _ _ _ fun ⟨x,hx⟩ => hr (hx ▸ x.2)

theorem zeroExtend_measurable {m : Icc a A → ℂ} (hm : Measurable m) : Measurable (zeroExtend m) :=
  (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurable_extend hm measurable_const

theorem zeroExtend_bound {m : Icc a A → ℂ} {C : ℝ} (hC : ∀ r, ‖m r‖ ≤ C) (h0 : 0 ≤ C) (r : ℝ) :
    ‖zeroExtend m r‖ ≤ C := by
  by_cases hr : r ∈ Icc a A
  · exact (congrArg norm (zeroExtend_of_mem m ⟨r,hr⟩)).trans_le (hC _)
  · rw [zeroExtend_of_notMem m hr,norm_zero]
    exact h0

section Datum

variable {E : Set Sphere} {h : Space → ℂ}

/-- The radial transform is the line transform of the radial input. -/
theorem radialTransform_eq (ha : 0 < a) (m : Icc a A → ℂ) {w : Sphere}
    (hw : w ∉ badAngles a A h) (s : ℝ) :
    radialTransform m h s w = line (radialInput m h w) s := by
  have h1 : ∫ r : Icc a A, Complex.exp (Complex.I * (r:ℝ) * s) * m r *
      h ((r:ℝ) • (w : Space)) * ((r:ℝ):ℂ)^2 ∂volume.comap Subtype.val =
        ∫ r in Icc a A, kernel r s * radialInput m h w r := by
    rw [← integral_subtype_comap measurableSet_Icc fun r => kernel r s * radialInput m h w r]
    refine integral_congr_ae (.of_forall fun r => ?_)
    have he : kernel (r:ℝ) s = Complex.exp (Complex.I * (r:ℝ) * s) := by
      rw [kernel]
      congr 1
      push_cast
      ring
    change _ = kernel (r:ℝ) s * radialInput m h w r
    rw [he,radialInput,zeroExtend_of_mem]
    ring
  rw [radialTransform,if_neg hw,h1,line,radial]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun r hr => ha.trans_le hr.1) fun r hr => ?_).symm
  rw [radialInput,zeroExtend_of_notMem m hr.2,zero_mul,zero_mul,mul_zero]

theorem radialInput_measurable {m : Icc a A → ℂ} (hm : Measurable m) (hh : Measurable h) :
    Measurable fun p : Sphere × ℝ => radialInput m h p.1 p.2 :=
  (((zeroExtend_measurable hm).comp measurable_snd).mul (hh.comp
    (measurable_snd.smul (measurable_subtype_coe.comp measurable_fst)))).mul
      ((Complex.measurable_ofReal.comp measurable_snd).pow_const 2)

theorem rayEnergy_measurable (hh : Measurable h) : Measurable (rayEnergy a A h) := by
  have h1 : Measurable fun p : Sphere × ℝ =>
      ‖h (p.2 • (p.1 : Space))‖ₑ^2 * ENNReal.ofReal (p.2^2) :=
    ((hh.comp (measurable_snd.smul (measurable_subtype_coe.comp measurable_fst))).enorm.pow_const
      2).mul (measurable_snd.pow_const 2).ennreal_ofReal
  exact h1.lintegral_prod_right'

/-- The exceptional set of directions is Borel and null, by polar integration. -/
theorem badAngles_null (ha : 0 < a) (hh : Measurable h) (h2 : MemLp h 2 volume) :
    MeasurableSet (badAngles a A h) ∧ σ (badAngles a A h) = 0 := by
  have hm := rayEnergy_measurable (a := a) (A := A) hh
  have h1 : (∫⁻ w, rayEnergy a A h w ∂σ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ((mem_two hh).mp h2).ne ?_
    rw [(polar_nonneg (hh.enorm.pow_const (2:ℕ))).2.1]
    refine lintegral_mono fun w => (lintegral_mono_set fun r hr => ha.trans_le hr.1).trans_eq ?_
    exact lintegral_congr fun r => mul_comm _ _
  refine ⟨measurableSet_eq_fun hm measurable_const,?_⟩
  have h3 := ae_iff.mp (ae_lt_top hm h1)
  simp only [not_lt,top_le_iff] at h3
  exact h3

/-- The extended square of the radial input in terms of the datum. -/
theorem radialInput_sq (m : Icc a A → ℂ) (h : Space → ℂ) (w : Sphere) (r : ℝ) :
    ‖radialInput m h w r‖ₑ^2 =
      ‖zeroExtend m r‖ₑ^2 * ‖h (r • (w : Space))‖ₑ^2 * ENNReal.ofReal (r^2)^2 := by
  have h1 : ‖(r:ℂ)^2‖ₑ = ENNReal.ofReal (r^2) := by
    rw [← ofReal_norm,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [radialInput,enorm_mul,enorm_mul,h1,mul_pow,mul_pow]

/-- Off the exceptional set the radial input is in `L²` and in `L¹`, for every bounded `m`. -/
theorem radialInput_mem (ha : 0 < a) (hh : Measurable h) {w : Sphere}
    (hw : w ∉ badAngles a A h) {m : Icc a A → ℂ} (hm : Measurable m) (hb : ∃ C, ∀ r, ‖m r‖ ≤ C) :
    MemLp (radialInput m h w) 2 radial ∧ Integrable (radialInput m h w) radial := by
  obtain ⟨C₀,hC₀⟩ := hb
  have hC : ∀ r, ‖m r‖ ≤ max C₀ 0 := fun r => (hC₀ r).trans (le_max_left _ _)
  have hM : Measurable (radialInput m h w) :=
    (radialInput_measurable hm hh).comp measurable_prodMk_left
  have hz (r : ℝ) (hr : r ∉ Icc a A) : radialInput m h w r = 0 := by
    rw [radialInput,zeroExtend_of_notMem m hr,zero_mul,zero_mul]
  have hi : radialInput m h w = (Icc a A).indicator (radialInput m h w) := by
    funext r
    by_cases hr : r ∈ Icc a A
    · rw [indicator_of_mem hr]
    · rw [indicator_of_notMem hr,hz r hr]
  have h1 : MemLp (radialInput m h w) 2 (volume.restrict (Icc a A)) := by
    refine (mem_two hM).mpr ?_
    have h3 : ∫⁻ r in Icc a A, ‖radialInput m h w r‖ₑ^2 ≤
        ENNReal.ofReal (max C₀ 0)^2 * ENNReal.ofReal (A^2) * rayEnergy a A h w := by
      rw [rayEnergy,← lintegral_const_mul' _ _ (by finiteness)]
      refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
      rw [radialInput_sq]
      have h4 : ‖zeroExtend m r‖ₑ ≤ ENNReal.ofReal (max C₀ 0) := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (zeroExtend_bound hC (le_max_right _ _) r)
      have h5 : ENNReal.ofReal (r^2) ≤ ENNReal.ofReal (A^2) :=
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (ha.le.trans hr.1) hr.2 2)
      calc ‖zeroExtend m r‖ₑ^2 * ‖h (r • (w : Space))‖ₑ^2 * ENNReal.ofReal (r^2)^2
          = ‖zeroExtend m r‖ₑ^2 * ENNReal.ofReal (r^2) *
              (‖h (r • (w : Space))‖ₑ^2 * ENNReal.ofReal (r^2)) := by ring
        _ ≤ _ := by gcongr
    exact h3.trans_lt (ENNReal.mul_lt_top (by finiteness) (lt_top_iff_ne_top.mpr hw))
  have hI : Icc a A ⊆ Ioi (0:ℝ) := fun r hr => ha.trans_le hr.1
  have hs : (volume.restrict (Ioi (0:ℝ))).restrict (Icc a A) = volume.restrict (Icc a A) := by
    rw [Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr hI]
  constructor
  · rw [hi]
    refine (memLp_indicator_iff_restrict measurableSet_Icc).mpr ?_
    rwa [radial,hs]
  · rw [hi]
    refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
    rw [IntegrableOn,radial,hs]
    exact h1.integrable one_le_two

theorem radialTransform_zero (m : Icc a A → ℂ) {w : Sphere} (hw : w ∈ badAngles a A h) (s : ℝ) :
    radialTransform m h s w = 0 := by
  rw [radialTransform,if_pos hw]

/-- The transform is jointly Borel in the level and the direction. -/
theorem radialTransform_measurable (ha : 0 < a) (hh : Measurable h) (h2 : MemLp h 2 volume)
    {m : Icc a A → ℂ} (hm : Measurable m) :
    Measurable fun p : ℝ × Sphere => radialTransform m h p.1 p.2 := by
  have hc : Continuous fun z : (ℝ × Sphere) × ℝ => kernel z.2 z.1.1 := by
    unfold kernel
    fun_prop
  have h0 := radialInput_measurable hm hh
  have hq : Measurable fun z : (ℝ × Sphere) × ℝ => (z.1.2,z.2) :=
    measurable_fst.snd.prodMk measurable_snd
  have h5 := h0.comp hq
  have h1 : Measurable fun z : (ℝ × Sphere) × ℝ => radialInput m h z.1.2 z.2 := h5
  have h3 : Measurable fun p : ℝ × Sphere => line (radialInput m h p.2) p.1 := by
    simp only [line]
    exact ((hc.measurable.mul h1).stronglyMeasurable.integral_prod_right' (ν := radial)).measurable
  have h4 : MeasurableSet {p : ℝ × Sphere | p.2 ∈ badAngles a A h} :=
    (badAngles_null ha hh h2).1.preimage measurable_snd
  have he : (fun p : ℝ × Sphere => radialTransform m h p.1 p.2) =
      {p : ℝ × Sphere | p.2 ∈ badAngles a A h}ᶜ.indicator
        fun p => line (radialInput m h p.2) p.1 := by
    funext p
    rcases Classical.em (p.2 ∈ badAngles a A h) with hp | hp
    · rw [indicator_of_notMem (show p ∉ {p : ℝ × Sphere | p.2 ∈ badAngles a A h}ᶜ from
        fun hn => hn hp),radialTransform_zero m hp]
    · rw [indicator_of_mem (show p ∈ {p : ℝ × Sphere | p.2 ∈ badAngles a A h}ᶜ from hp),
        radialTransform_eq ha m hp]
  rw [he]
  exact h3.indicator h4.compl

theorem radialTransform_continuous (ha : 0 < a) (hh : Measurable h) {m : Icc a A → ℂ}
    (hm : Measurable m) (hb : ∃ C, ∀ r, ‖m r‖ ≤ C) (w : Sphere) :
    Continuous fun s => radialTransform m h s w := by
  rcases Classical.em (w ∈ badAngles a A h) with hw | hw
  · simp only [radialTransform_zero m hw]
    exact continuous_const
  · simp only [radialTransform_eq ha m hw]
    obtain ⟨h1,h3⟩ := radialInput_mem ha hh hw hm hb
    exact (line_plancherel h3 h1).1

/-- The datum vanishes on the rays of directions off `E`. -/
theorem cone_ray (ha : 0 < a) (hs : ∀ ξ, ξ ∉ annularCone E a A → h ξ = 0) {w : Sphere}
    (hw : w ∉ E) {r : ℝ} (hr : r ∈ Icc a A) : h (r • (w : Space)) = 0 := by
  refine hs _ fun ⟨r',hr',w',hw',he⟩ => hw ?_
  have h0 : 0 < r := ha.trans_le hr.1
  have h1 : r = r' := by
    have h3 := congrArg norm he
    rwa [norm_smul,norm_smul,norm_eq_of_mem_sphere,norm_eq_of_mem_sphere,mul_one,mul_one,
      Real.norm_of_nonneg h0.le,Real.norm_of_nonneg (ha.le.trans hr'.1)] at h3
  subst h1
  rwa [Subtype.ext (smul_right_injective Space h0.ne' he)]

/-- Radial Plancherel for the family of transforms. -/
theorem radialTransform_square (ha : 0 < a) (hE : MeasurableSet E) (hh : Measurable h)
    (h2 : MemLp h 2 volume) (hs : ∀ ξ, ξ ∉ annularCone E a A → h ξ = 0) {m : Icc a A → ℂ}
    (hm : Measurable m) (hb : ∃ C, ∀ r, ‖m r‖ ≤ C) :
    (∫⁻ w in E, (∫⁻ s, ‖radialTransform m h s w‖ₑ^2) ∂σ) =
      ENNReal.ofReal (2*π) * ∫⁻ ξ, ‖zeroExtend m ‖ξ‖‖ₑ^2 * ‖ξ‖ₑ^2 * ‖h ξ‖ₑ^2 := by
  have h1 : ∀ᵐ w ∂σ, ∫⁻ s, ‖radialTransform m h s w‖ₑ^2 =
      ENNReal.ofReal (2*π) * ∫⁻ r, ‖radialInput m h w r‖ₑ^2 ∂radial := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (badAngles_null (A := A) ha hh h2).2]
      with w hw
    obtain ⟨h1,h3⟩ := radialInput_mem ha hh hw hm hb
    simp only [radialTransform_eq ha m hw]
    exact (line_plancherel h3 h1).2
  have h0 (w : Sphere) (hw : w ∉ E) (r : ℝ) : radialInput m h w r = 0 := by
    rw [radialInput]
    by_cases hr : r ∈ Icc a A
    · rw [cone_ray ha hs hw hr,mul_zero,zero_mul]
    · rw [zeroExtend_of_notMem m hr,zero_mul,zero_mul]
  have hM : Measurable fun ξ : Space => ‖zeroExtend m ‖ξ‖‖ₑ^2 * ‖ξ‖ₑ^2 * ‖h ξ‖ₑ^2 :=
    ((((zeroExtend_measurable hm).comp measurable_norm).enorm.pow_const 2).mul
      (measurable_id.enorm.pow_const 2)).mul (hh.enorm.pow_const 2)
  rw [(polar_nonneg hM).2.1,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator hE]
  refine lintegral_congr_ae ?_
  filter_upwards [h1] with w hw
  have h3 : ENNReal.ofReal (2*π) * ∫⁻ r, ‖radialInput m h w r‖ₑ^2 ∂radial =
      ENNReal.ofReal (2*π) * ∫⁻ r, weight (fun ξ : Space =>
        ‖zeroExtend m ‖ξ‖‖ₑ^2 * ‖ξ‖ₑ^2 * ‖h ξ‖ₑ^2) (r,w) ∂radial := by
    refine congrArg _ (setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_)
    have hr' : 0 < r := hr
    have h4 : ‖r • (w : Space)‖ = r := by
      rw [norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_of_nonneg hr'.le]
    have h5 : ‖r • (w : Space)‖ₑ = ENNReal.ofReal r := by rw [← ofReal_norm,h4]
    simp only [weight,h4,h5]
    rw [radialInput_sq,ENNReal.ofReal_pow hr'.le]
    ring
  by_cases hw' : w ∈ E
  · rw [indicator_of_mem hw',hw,h3]
  · rw [indicator_of_notMem hw',← h3]
    simp only [h0 w hw',enorm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      lintegral_zero,mul_zero]

/-- The datum with a bounded multiplier is integrable, since the annulus has finite volume, and
remains square integrable with the weight `|ξ|`. -/
theorem multiplied_datum (ha : 0 < a) (hh : Measurable h) (h2 : MemLp h 2 volume)
    (hs : ∀ ξ, ξ ∉ annularCone E a A → h ξ = 0) {m : Icc a A → ℂ} (hm : Measurable m)
    (hb : ∃ C, ∀ r, ‖m r‖ ≤ C) :
    Integrable (fun ξ : Space => zeroExtend m ‖ξ‖ * h ξ) volume ∧
      MemLp (fun ξ : Space => (‖ξ‖:ℂ) * (zeroExtend m ‖ξ‖ * h ξ)) 2 volume := by
  obtain ⟨C₀,hC₀⟩ := hb
  have hC : ∀ r, ‖m r‖ ≤ max C₀ 0 := fun r => (hC₀ r).trans (le_max_left _ _)
  have hn (ξ : Space) (hξ : ξ ∈ annularCone E a A) : 0 ≤ A ∧ ‖ξ‖ ≤ A := by
    obtain ⟨r,hr,w,-,rfl⟩ := hξ
    have h0 : 0 ≤ r := ha.le.trans hr.1
    rw [norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_of_nonneg h0]
    exact ⟨h0.trans hr.2,hr.2⟩
  have hM : Measurable fun ξ : Space => zeroExtend m ‖ξ‖ :=
    (zeroExtend_measurable hm).comp measurable_norm
  have h1 : Integrable h volume := by
    have h3 : IntegrableOn h (Metric.closedBall 0 A) volume := by
      haveI : IsFiniteMeasure (volume.restrict (Metric.closedBall (0:Space) A)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
      exact (h2.mono_measure Measure.restrict_le_self).integrable one_le_two
    refine h3.integrable_of_forall_notMem_eq_zero fun ξ hξ => hs ξ fun hc => hξ ?_
    exact mem_closedBall_zero_iff.mpr (hn ξ hc).2
  constructor
  · exact h1.bdd_mul hM.aestronglyMeasurable
      (.of_forall fun ξ => zeroExtend_bound hC (le_max_right _ _) _)
  · refine h2.of_le_mul (c := |A| * max C₀ 0) ((Complex.measurable_ofReal.comp
      measurable_norm).mul (hM.mul hh)).aestronglyMeasurable (.of_forall fun ξ => ?_)
    by_cases hξ : ξ ∈ annularCone E a A
    · rw [norm_mul,norm_mul,Complex.norm_real,norm_norm,mul_assoc]
      exact mul_le_mul ((hn ξ hξ).2.trans (le_abs_self A)) (mul_le_mul_of_nonneg_right
        (zeroExtend_bound hC (le_max_right _ _) _) (norm_nonneg _)) (by positivity) (abs_nonneg A)
    · rw [hs ξ hξ,mul_zero,mul_zero,norm_zero,mul_zero]

/-- Two versions of the datum have the same radial inputs almost everywhere off one null set of
directions, for every `m`, and the same transforms at every level. -/
theorem version_change {h' : Space → ℂ} (ha : 0 < a) (hh : Measurable h) (hh' : Measurable h')
    (he : h =ᵐ[volume] h') : ∃ N : Set Sphere, MeasurableSet N ∧ σ N = 0 ∧ ∀ w ∉ N,
      ∀ m : Icc a A → ℂ, radialInput m h w =ᵐ[radial] radialInput m h' w ∧
        ∀ s, radialTransform m h s w = radialTransform m h' s w := by
  have h1 := Initial.ScalarAssembly.ray_ae hh hh' he
  obtain ⟨N,hN,hN0,hN'⟩ := exists_measurable_superset_of_null (ae_iff.mp h1)
  refine ⟨N,hN0,hN',fun w hw m => ?_⟩
  have h3 : ∀ᵐ r ∂radial, h (r • (w : Space)) = h' (r • (w : Space)) := by
    by_contra hc
    exact hw (hN hc)
  have h4 : radialInput m h w =ᵐ[radial] radialInput m h' w :=
    h3.mono fun r hr => by rw [radialInput,radialInput,hr]
  refine ⟨h4,fun s => ?_⟩
  have h5 : rayEnergy a A h w = rayEnergy a A h' w :=
    lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset
      (fun r hr => ha.trans_le hr.1) h3).mono fun r hr => by
        change ‖h _‖ₑ^2 * _ = ‖h' _‖ₑ^2 * _
        rw [hr])
  have h6 : w ∈ badAngles a A h ↔ w ∈ badAngles a A h' := by
    change _ = _ ↔ _ = _
    rw [h5]
  rcases Classical.em (w ∈ badAngles a A h) with hb | hb
  · rw [radialTransform_zero m hb,radialTransform_zero m (h6.mp hb)]
  · rw [radialTransform_eq ha m hb,radialTransform_eq ha m fun hc => hb (h6.mpr hc)]
    exact integral_congr_ae (h4.mono fun r hr => congrArg (kernel r s * ·) hr)

end Datum

/-- Item (22). The exceptional set of directions is Borel, null and independent of the
multiplier. Off it all radial inputs belong to `L²` and `L¹`. For every bounded Borel multiplier
the datum `mh` is in `L¹` with `|ξ|mh` in `L²`, and the transform is jointly Borel, continuous in
the level and satisfies the radial Plancherel identity. For `m = 1/λ` the square is `2π‖h‖²`. -/
theorem radial_reduction {E : Set Sphere} (hE : MeasurableSet E) {a A : ℝ} (ha : 0 < a)
    (_haA : a < A) {h : Space → ℂ} (hh : Measurable h) (h2 : MemLp h 2 volume)
    (hs : ∀ ξ, ξ ∉ annularCone E a A → h ξ = 0) :
    (MeasurableSet (badAngles a A h) ∧ σ (badAngles a A h) = 0) ∧
    (∀ m : Icc a A → ℂ, Measurable m → (∃ C, ∀ r, ‖m r‖ ≤ C) →
      (∀ w ∉ badAngles a A h,
        MemLp (radialInput m h w) 2 radial ∧ Integrable (radialInput m h w) radial) ∧
      (∀ w ∈ badAngles a A h, ∀ s, radialTransform m h s w = 0) ∧
      Integrable (fun ξ : Space => zeroExtend m ‖ξ‖ * h ξ) volume ∧
      MemLp (fun ξ : Space => (‖ξ‖:ℂ) * (zeroExtend m ‖ξ‖ * h ξ)) 2 volume ∧
      Measurable (fun p : ℝ × Sphere => radialTransform m h p.1 p.2) ∧
      (∀ w, Continuous fun s => radialTransform m h s w) ∧
      (∫⁻ w in E, (∫⁻ s, ‖radialTransform m h s w‖ₑ^2) ∂σ) =
        ENNReal.ofReal (2*π) * ∫⁻ ξ, ‖zeroExtend m ‖ξ‖‖ₑ^2 * ‖ξ‖ₑ^2 * ‖h ξ‖ₑ^2) ∧
    (∫⁻ w in E, (∫⁻ s, ‖radialTransform (fun r : Icc a A => (((r:ℝ)⁻¹ : ℝ) : ℂ)) h s w‖ₑ^2) ∂σ) =
      ENNReal.ofReal (2*π) * ∫⁻ ξ, ‖h ξ‖ₑ^2 := by
  refine ⟨badAngles_null ha hh h2,fun m hm hb => ?_,?_⟩
  · obtain ⟨h1,h3⟩ := multiplied_datum ha hh h2 hs hm hb
    exact ⟨fun w hw => radialInput_mem ha hh hw hm hb,fun w hw => radialTransform_zero m hw,h1,h3,
      radialTransform_measurable ha hh h2 hm,radialTransform_continuous ha hh hm hb,
      radialTransform_square ha hE hh h2 hs hm hb⟩
  · have hm : Measurable fun r : Icc a A => (((r:ℝ)⁻¹ : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp measurable_subtype_coe.inv
    rw [radialTransform_square ha hE hh h2 hs hm ⟨a⁻¹,fun r => by
      rw [Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr (ha.le.trans r.2.1))]
      exact inv_anti₀ ha r.2.1⟩]
    refine congrArg _ (lintegral_congr fun ξ => ?_)
    by_cases hξ : ξ ∈ annularCone E a A
    · obtain ⟨r,hr,w,-,rfl⟩ := hξ
      have h0 : 0 < r := ha.trans_le hr.1
      have h1 : ‖r • (w : Space)‖ = r := by
        rw [norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_of_nonneg h0.le]
      have h3 : ‖r • (w : Space)‖ₑ = ‖r‖ₑ := by
        rw [← ofReal_norm,h1,Real.enorm_of_nonneg h0.le]
      have h4 : ‖((r⁻¹ : ℝ) : ℂ)‖ₑ = ‖r⁻¹‖ₑ := by
        rw [← ofReal_norm,Complex.norm_real,ofReal_norm]
      rw [h1,zeroExtend_of_mem _ ⟨r,hr⟩,h3,h4,← mul_pow,← enorm_mul,inv_mul_cancel₀ h0.ne',
        enorm_one,one_pow,one_mul]
    · rw [hs ξ hξ,enorm_zero,zero_pow two_ne_zero,mul_zero]

/-- Item (22), a Borel level may be substituted without changing the angular class. -/
theorem level_substitution {a A : ℝ} (ha : 0 < a) {h h' : Space → ℂ} (hh : Measurable h)
    (hh' : Measurable h') (h2 : MemLp h 2 volume) (he : h =ᵐ[volume] h') {m : Icc a A → ℂ}
    (hm : Measurable m) {s : Sphere → ℝ} (hs : Measurable s) :
    Measurable (fun w => radialTransform m h (s w) w) ∧
      (fun w => radialTransform m h (s w) w) =ᵐ[σ] fun w => radialTransform m h' (s w) w := by
  obtain ⟨N,-,hN,h1⟩ := version_change (A := A) ha hh hh' he
  have h3 := (radialTransform_measurable ha hh h2 hm).comp (hs.prodMk measurable_id)
  refine ⟨h3,?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN] with w hw
  exact (h1 w hw m).2 _

/-- Item (22), the cone over a Borel set of directions is Borel. -/
theorem annularCone_measurable {E : Set Sphere} (hE : MeasurableSet E) {a A : ℝ} (ha : 0 < a) :
    MeasurableSet (annularCone E a A) := by
  have he : annularCone E a A = (fun ξ : Space => ‖ξ‖) ⁻¹' Icc a A ∩ unit ⁻¹' E := by
    ext ξ
    constructor
    · rintro ⟨r,hr,w,hw,rfl⟩
      have h0 : 0 < r := ha.trans_le hr.1
      have h1 : ‖r • (w : Space)‖ = r := by
        rw [norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_of_nonneg h0.le]
      have h2 : unit (r • (w : Space)) = w := Subtype.ext (by
        rw [unit_apply (norm_pos_iff.mp (h0.trans_eq h1.symm)),h1,smul_smul,
          inv_mul_cancel₀ h0.ne',one_smul])
      exact ⟨by rwa [mem_preimage,h1],by rwa [mem_preimage,h2]⟩
    · rintro ⟨h1,h2⟩
      have h0 : ξ ≠ 0 := norm_pos_iff.mp (ha.trans_le h1.1)
      exact ⟨‖ξ‖,h1,unit ξ,h2,by rw [unit_apply h0,smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0),one_smul]⟩
  rw [he]
  exact (measurable_norm measurableSet_Icc).inter (unit_measurable hE)

/-- Item (22), the choice of the representative. A class in `L²(ℝ³)` that vanishes almost
everywhere off the cone has a Borel representative that vanishes there everywhere. -/
theorem cone_representative {E : Set Sphere} (hE : MeasurableSet E) {a A : ℝ} (ha : 0 < a)
    (f : Lp ℂ 2 (volume : Measure Space)) (hf : ∀ᵐ ξ, ξ ∉ annularCone E a A → f ξ = 0) :
    ∃ h : Space → ℂ, Measurable h ∧ MemLp h 2 volume ∧ f =ᵐ[volume] h ∧
      ∀ ξ, ξ ∉ annularCone E a A → h ξ = 0 := by
  obtain ⟨g,hg,hfg⟩ := (class_representative ENNReal.ofNat_lt_top).2 f
  have h1 : f =ᵐ[volume] (annularCone E a A).indicator g := by
    filter_upwards [hf,hfg] with ξ h1 h2
    by_cases hξ : ξ ∈ annularCone E a A
    · rw [indicator_of_mem hξ,h2]
    · rw [indicator_of_notMem hξ,h1 hξ]
  exact ⟨_,hg.indicator (annularCone_measurable hE ha),(Lp.memLp f).ae_eq h1,h1,
    fun ξ hξ => indicator_of_notMem hξ _⟩

end Curvature.FIO.PhysicalSymbol.Background
