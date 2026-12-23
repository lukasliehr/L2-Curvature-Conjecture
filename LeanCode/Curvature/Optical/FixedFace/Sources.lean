import Curvature.Optical.FixedFace.Components
import Curvature.Optical.FixedFace.Current.CylinderBound
import Curvature.Optical.FixedFace.Entry
import Curvature.Optical.Lapse.Bounds.Traces

/-!
# The bulk sources on a fixed face

For `st:fd109-1:cylinder-energy` and `st:fd109-1:energy-projections`. The norms for `n dt dA_t` of
k, of `a = d log n`, of the full leaf Hessian of n and of the leaf differential of `T n` are bounded
by the entry bounds and by the lapse traces for the chart family of the face.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open Bel (ChartPoint ChartSpace)
open Cylinder (Base domain)
open Heat.Plane (X)
open Lapse.Framed (len len_nonneg)
open NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-! ## Powers and integrals -/

section Powers

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f : Y → ℝ} {n : ℕ}

theorem power_lintegral (f : Y → ℝ) (hn : n ≠ 0) :
    ∫⁻ y, ENNReal.ofReal (|f y| ^ n) ∂μ = eLpNorm f n μ ^ n := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := n) (by exact_mod_cast hn)
  simp only [ENNReal.coe_natCast,NNReal.coe_natCast,ENNReal.rpow_natCast] at h
  refine Eq.trans (lintegral_congr fun x => ?_) h.symm
  rw [Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _)]

theorem power_integral (hf : AEStronglyMeasurable f μ) (hn : n ≠ 0) {b : ℝ} (hb : 0 ≤ b)
    (h : eLpNorm f n μ ≤ ENNReal.ofReal b) :
    Integrable (fun y => |f y| ^ n) μ ∧ ∫ y, |f y| ^ n ∂μ ≤ b ^ n := by
  have hl : ∫⁻ y, ENNReal.ofReal (|f y| ^ n) ∂μ ≤ ENNReal.ofReal (b ^ n) := by
    rw [power_lintegral f hn,ENNReal.ofReal_pow hb]
    exact pow_le_pow_left' h n
  have hp : 0 ≤ᵐ[μ] fun y => |f y| ^ n := .of_forall fun y => pow_nonneg (abs_nonneg _) n
  have hm : AEStronglyMeasurable (fun y => |f y| ^ n) μ := hf.norm.pow n
  refine ⟨⟨hm,(hasFiniteIntegral_iff_ofReal hp).mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hp hm]
  exact ENNReal.toReal_le_of_le_ofReal (pow_nonneg hb n) hl

/-- The square norm of a square root. -/
theorem root_norm (hf : ∀ y, 0 ≤ f y) {b : ℝ} (hb : 0 ≤ b)
    (h : ∫⁻ y, ENNReal.ofReal (f y) ∂μ ≤ ENNReal.ofReal (b ^ 2)) :
    eLpNorm (fun y => √(f y)) 2 μ ≤ ENNReal.ofReal b := by
  have he := power_lintegral (μ := μ) (fun y => √(f y)) two_ne_zero
  simp only [sq_abs,Real.sq_sqrt (hf _),Nat.cast_ofNat] at he
  rw [he,ENNReal.ofReal_pow hb] at h
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).mp h

/-- The square norm of a square. -/
theorem square_norm {b : ℝ} (hb : 0 ≤ b) (h : eLpNorm f 4 μ ≤ ENNReal.ofReal b) :
    eLpNorm (fun y => f y ^ 2) 2 μ ≤ ENNReal.ofReal (b ^ 2) := by
  have he := power_lintegral (μ := μ) (fun y => f y ^ 2) two_ne_zero
  have h₄ := power_lintegral (μ := μ) f (n := 4) (by norm_num)
  have hs (y : Y) : |f y ^ 2| ^ 2 = |f y| ^ 4 := by rw [abs_pow]; ring
  simp only [hs,Nat.cast_ofNat] at he h₄
  rw [h₄] at he
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
  rw [← he,← ENNReal.ofReal_pow (sq_nonneg b),show (b ^ 2) ^ 2 = b ^ 4 by ring,
    ENNReal.ofReal_pow hb]
  exact pow_le_pow_left' h 4

/-- The Hölder inequality for the exponents `4,4,2`. -/
theorem product_norm {a : Y → ℝ} (ha : AEStronglyMeasurable a μ) (hf : AEStronglyMeasurable f μ)
    {b c : ℝ} (hb : 0 ≤ b) (h₁ : eLpNorm a 4 μ ≤ ENNReal.ofReal b)
    (h₂ : eLpNorm f 4 μ ≤ ENNReal.ofReal c) :
    eLpNorm (fun y => a y * f y) 2 μ ≤ ENNReal.ofReal (b * c) := by
  haveI : ENNReal.HolderTriple 4 4 2 := ⟨by
    have h : ((4:ℝ≥0∞))⁻¹ = 2⁻¹ * 2⁻¹ := by
      rw [← ENNReal.mul_inv (by simp) (by simp)]
      norm_num
    rw [h,← mul_add,ENNReal.inv_two_add_inv_two,mul_one]⟩
  refine (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) hf ha).trans ?_
  rw [ENNReal.ofReal_mul hb]
  exact mul_le_mul' h₁ h₂

/-- The square norm of a combination with nonnegative factors. -/
theorem combination_norm {a : Y → ℝ} (ha : AEStronglyMeasurable a μ)
    (hf : AEStronglyMeasurable f μ) {c d p q : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (h₁ : eLpNorm a 2 μ ≤ ENNReal.ofReal p) (h₂ : eLpNorm f 2 μ ≤ ENNReal.ofReal q) :
    eLpNorm (fun y => c * a y + d * f y) 2 μ ≤ ENNReal.ofReal (c * p + d * q) := by
  have h (r : ℝ) (hr : 0 ≤ r) (u : Y → ℝ) :
      eLpNorm (fun y => r * u y) 2 μ = ENNReal.ofReal r * eLpNorm u 2 μ := by
    refine (eLpNorm_const_smul r u 2 μ).trans ?_
    rw [Real.enorm_eq_ofReal hr]
  refine (eLpNorm_add_le (ha.const_mul c) (hf.const_mul d) (by norm_num)).trans ?_
  rw [h c hc,h d hd,ENNReal.ofReal_add (mul_nonneg hc hp) (mul_nonneg hd hq),
    ENNReal.ofReal_mul hc,ENNReal.ofReal_mul hd]
  exact add_le_add (mul_le_mul_right h₁ _) (mul_le_mul_right h₂ _)

end Powers

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η}

namespace Charts

variable (C : Charts B K) (v : ℝ) {s : ℝ} (hs : s ∈ Ioc 0 S) {z : Base}

local notation "𝓐" => C.cylinder v hs
local notation "𝓢" => setting B
local notation "D" => domain s

theorem ν_continuous : (C.plane v hs).ν ≪ volume.restrict D := by
  rw [C.plane_ν v hs]
  exact (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous _ _)

theorem ν_domain : ∀ᵐ z ∂(C.plane v hs).ν, z ∈ D :=
  (C.ν_continuous v hs).ae_le (ae_restrict_mem (domain_measurable s))

theorem ν_measurable {f : Base → ℝ} (hf : ContinuousOn f D) :
    AEStronglyMeasurable f (C.plane v hs).ν :=
  (hf.aestronglyMeasurable (domain_measurable s)).mono_ac (C.ν_continuous v hs)

include hs in
theorem face_continuous {f : ChartPoint → ℝ} (hf : ContinuousOn f (Lapse.slab S)) :
    ContinuousOn (fun z => f (C.faceIn v z)) D :=
  hf.comp (C.faceIn_on v hs).continuousOn fun _ hz => C.faceIn_maps v hs hz

theorem len_on {ι : Type*} [Fintype ι] {U : ι → ChartPoint → ℝ}
    (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (Lapse.slab S)) : ContinuousOn (len U) (Lapse.slab S) :=
  (continuousOn_finsetSum _ fun i _ => (hU i).continuousOn.pow 2).sqrt

/-- The length of k on the face. -/
theorem entries_len (hz : z ∈ D) :
    ‖(𝓐).kEntries z‖ = len (secondEntries B) (C.faceIn v z) := by
  have h : ‖(𝓐).kEntries z‖ ^ 2 = len (secondEntries B) (C.faceIn v z) ^ 2 := by
    refine ((𝓐).entries_size (𝓢) hz).trans ((setting_normSqK B (C.face v z)).trans ?_)
    rw [C.incl_face v (times_mem hs hz)]
  exact (pow_left_inj₀ (norm_nonneg _) (len_nonneg _ _) two_ne_zero).mp h

theorem log_len (hz : z ∈ D) :
    (𝓢).normSqA ((𝓐).Φ z) = len B.aa (C.faceIn v z) ^ 2 := by
  refine (setting_normSqA B (C.face v z)).trans ?_
  rw [C.incl_face v (times_mem hs hz)]

theorem hessian_face (hz : z ∈ D) :
    (𝓢).hessianSize ((𝓐).Φ z) = B.hessianLength B.n (C.faceIn v z) := by
  refine (setting_hessianSize B (C.face v z)).trans ?_
  rw [C.incl_face v (times_mem hs hz)]

/-- The six bulk norms on the face, all for `n dt dA_t`. -/
structure Sources (e : ℝ) : Prop where
  second_two : eLpNorm (fun z => len (secondEntries B) (C.faceIn v z)) 2 (C.plane v hs).ν ≤
    ENNReal.ofReal e
  second_four : eLpNorm (fun z => len (secondEntries B) (C.faceIn v z)) 4 (C.plane v hs).ν ≤
    ENNReal.ofReal e
  log_two : eLpNorm (fun z => len B.aa (C.faceIn v z)) 2 (C.plane v hs).ν ≤ ENNReal.ofReal e
  log_four : eLpNorm (fun z => len B.aa (C.faceIn v z)) 4 (C.plane v hs).ν ≤ ENNReal.ofReal e
  hessian : eLpNorm (fun z => B.hessianLength B.n (C.faceIn v z)) 2 (C.plane v hs).ν ≤
    ENNReal.ofReal e
  time : eLpNorm (fun z => B.gradientLength (B.dT B.n) (C.faceIn v z)) 2 (C.plane v hs).ν ≤
    ENNReal.ofReal e

end Charts

/-- All bulk sources are of size η, with a constant chosen before the data. -/
theorem bulk_sources (K Λ : ℝ) (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) : ∃ c : ℝ, 0 < c ∧
    ∀ (S η : ℝ) (B : Lapse.Data S Λ η) (C : Charts B K) (v s h : ℝ) (F : Face C v s h),
      C.Sources v F.time (c * η) := by
  obtain ⟨c₁,h₁,H₁⟩ := entry_cap K Λ hK hΛ
  obtain ⟨c₂,h₂,H₂⟩ := Lapse.lapse_traces Λ K hΛ hK
  refine ⟨c₁+c₂,add_pos h₁ h₂,fun S η B C v s h F => ?_⟩
  obtain ⟨-,hk,ha⟩ := H₁ S η B C v s h F
  have hl := H₂ S η B C.small 0 s (C.chartFamily F.time) v
  have hη := B.range.1
  have e₁ : ENNReal.ofReal (c₁*η) ≤ ENNReal.ofReal ((c₁+c₂)*η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hη)
  have e₂ : ENNReal.ofReal (c₂*η) ≤ ENNReal.ofReal ((c₁+c₂)*η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hη)
  have hs {f : ChartPoint → ℝ} (hf : ContinuousOn f (Lapse.slab S))
      (h : eLpNorm f 2 ((C.chartFamily F.time).sheet v) ≤ ENNReal.ofReal (c₂*η)) :
      eLpNorm (fun z => f (C.faceIn v z)) 2 (C.plane v F.time).ν ≤ ENNReal.ofReal ((c₁+c₂)*η) := by
    rw [C.sheet_norm v F.time hf] at h
    exact (eLpNorm_mono_measure _ (C.ν_le v F.time)).trans (h.trans e₂)
  exact ⟨(le_self_add.trans hk).trans e₁,(le_add_self.trans hk).trans e₁,
    (le_self_add.trans ha).trans e₁,(le_add_self.trans ha).trans e₁,
    hs (B.hessianLength_continuous B.lapse_smooth) ((le_add_self.trans le_self_add).trans hl),
    hs (B.gradientLength_continuous (B.dT_smooth B.lapse_smooth)) (le_add_self.trans hl)⟩

end Curvature.Optical.FixedFace
