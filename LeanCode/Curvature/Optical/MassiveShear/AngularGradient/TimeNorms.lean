import Curvature.Optical.MassiveShear.AngularGradient.Entries

/-!
# Integration in time of the bounds on the cuts

For `st:fd116-2:angular-gradient`. On each cut the square of the `L²` norm and the sixth power of
the `L⁶` norm are at most multiples of `(b+aN)²`, where `N` is the `L²` norm of the comparison
function. Since `S ≤ 1` the integral in time is at most `2b²+2a²‖N‖²`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGradient (Entry columns columnCost columnCost_nonneg sixCost sixCost_pos)
open Angular (Sphere Space)
open Heat.Parameter (Time)
open Massive (W₂)
open Sharp (X slab)
open Sharp.Frame (Word)

/-- A power of a bound is a bound of the same order. -/
theorem AngularGradient.root_le {n : ℕ} (hn : n ≠ 0) {x : ℝ≥0∞} {c η : ℝ} (hc : 0 ≤ c)
    (hη : 0 ≤ η) (h : x ^ n ≤ ENNReal.ofReal (c*η^n)) : x ≤ ENNReal.ofReal ((1+c)*η) := by
  have h₁ : c ≤ (1+c)^n :=
    (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (le_add_of_nonneg_right hc) hn)
  have h₂ : c*η^n ≤ ((1+c)*η)^n := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h₁ (pow_nonneg hη n)
  have h₃ := h.trans (ENNReal.ofReal_le_ofReal h₂)
  rw [ENNReal.ofReal_pow (mul_nonneg (add_nonneg zero_le_one hc) hη)] at h₃
  exact (ENNReal.pow_le_pow_left_iff hn).mp h₃

private theorem mass_square {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) (n : ℕ)
    (hn : n ≠ 0) : eLpNorm f n μ ^ n = ∫⁻ x, ‖f x‖ₑ ^ n ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := (n : NNReal))
    (Nat.cast_ne_zero.mpr hn)
  simpa only [NNReal.coe_natCast,ENNReal.rpow_natCast,ENNReal.coe_natCast] using h

/-- The square of the norm on the slab is the integral of the squares on the slices. -/
theorem AngularGradient.slab_square {S : ℝ} {f : ℝ × X → ℝ}
    (hf : ContinuousOn f (ClosedData.cylinder 0 S X)) :
    ∫⁻ t in Icc 0 S, eLpNorm (fun y => f (t,y)) 2 volume ^ 2 = eLpNorm f 2 (slab S) ^ 2 := by
  have hm : AEStronglyMeasurable f (slab S) := by
    rw [Sharp.slab_closed]
    exact hf.aestronglyMeasurable (measurableSet_Icc.prod .univ)
  have h (μ : Measure X) (g : X → ℝ) := mass_square μ g 2 two_ne_zero
  have h' := mass_square (slab S) f 2 two_ne_zero
  simp only [Nat.cast_ofNat] at h h'
  rw [h',slab,lintegral_prod _ (hm.enorm.pow_const 2)]
  exact lintegral_congr fun t => h volume _

namespace Face

variable {S : ℝ} {G : Geometry S} {v : ℝ} {θ : Sphere} (F : Face G v θ)

/-- The power of a norm on the face is the integral of the powers of the norms on the cuts. -/
theorem bulk_power {g : ℝ × Space → ℝ} (hg : ContinuousOn (g ∘ F.Φ) (ClosedData.cylinder 0 S X))
    {n : ℕ} (hn : n ≠ 0) : F.bulk n g ^ n = ∫⁻ t in Icc 0 S, F.leaf n g t ^ n := by
  have hs : MeasurableSet (ClosedData.cylinder 0 S X) := measurableSet_Icc.prod .univ
  have hm : AEMeasurable (fun z => ‖(g ∘ F.Φ) z‖ₑ ^ n) (slab S) := by
    rw [Sharp.slab_closed]
    exact (hg.aestronglyMeasurable hs).enorm.pow_const n
  have hJ : AEMeasurable (fun z => ENNReal.ofReal (F.setting.J z)) (slab S) := by
    rw [Sharp.slab_closed]
    exact (F.setting.J_smooth.continuousOn.aemeasurable hs).ennreal_ofReal
  rw [bulk,mass_square _ _ n hn,CutTrace.areaSlab,
    lintegral_withDensity_eq_lintegral_mul₀ hJ hm,slab]
  refine (lintegral_prod _ (hJ.mul hm)).trans (setLIntegral_congr_fun measurableSet_Icc
    fun t ht => ?_)
  have hd : Continuous fun y => F.setting.J (t,y) :=
    F.setting.J_smooth.continuousOn.comp_continuous (by fun_prop) fun y => ⟨ht,mem_univ y⟩
  have hc : Continuous fun y => (g ∘ F.Φ) (t,y) :=
    hg.comp_continuous (by fun_prop) fun y => ⟨ht,mem_univ y⟩
  change _ = F.leaf n g t ^ n
  rw [leaf,mass_square _ _ n hn]
  exact (lintegral_withDensity_eq_lintegral_mul₀ hd.measurable.ennreal_ofReal.aemeasurable
    (hc.measurable.enorm.pow_const n).aemeasurable).symm

end Face

private theorem square_add (a b : ℝ≥0∞) : (a+b) ^ 2 ≤ 2*a^2 + 2*b^2 := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b one_le_two
  rw [show (2:ℝ) - 1 = 1 by norm_num,ENNReal.rpow_one,mul_add] at h
  simpa only [ENNReal.rpow_two] using h

private theorem time_mass {S : ℝ} (hS : S ≤ 1) {a b : ℝ} (N : ℝ → ℝ≥0∞) :
    ∫⁻ t in Icc 0 S, (ENNReal.ofReal b + ENNReal.ofReal a * N t) ^ 2 ≤
      2 * ENNReal.ofReal b ^ 2 + 2 * ENNReal.ofReal a ^ 2 * ∫⁻ t in Icc 0 S, N t ^ 2 := by
  have h₁ : volume (Icc 0 S) ≤ 1 := by
    rw [Real.volume_Icc,sub_zero]
    exact ENNReal.ofReal_le_one.mpr hS
  calc _ ≤ ∫⁻ t in Icc 0 S, (2 * ENNReal.ofReal b ^ 2 + 2 * ENNReal.ofReal a ^ 2 * N t ^ 2) := by
        refine lintegral_mono fun t => (square_add _ _).trans_eq ?_
        rw [mul_pow,mul_assoc]
    _ = 2 * ENNReal.ofReal b ^ 2 * volume (Icc 0 S) +
        2 * ENNReal.ofReal a ^ 2 * ∫⁻ t in Icc 0 S, N t ^ 2 := by
        rw [lintegral_add_left measurable_const,setLIntegral_const,lintegral_const_mul' _ _
          (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
    _ ≤ _ := add_le_add ((mul_le_mul' le_rfl h₁).trans_eq (mul_one _)) le_rfl

/-- The constant of the integral in time. -/
def massCost (a b E : ℝ) : ℝ := 2*b^2 + 2*a^2*E^2

theorem massCost_nonneg (a b E : ℝ) : 0 ≤ massCost a b E := by
  unfold massCost
  positivity

private theorem comparison_mass {S : ℝ} (hS : S ≤ 1) {a b E η : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hE : 0 ≤ E) (hη : 0 ≤ η) {f : ℝ × X → ℝ} (hf : ContinuousOn f (ClosedData.cylinder 0 S X))
    (hF : eLpNorm f 2 (slab S) ≤ ENNReal.ofReal (E*η)) :
    ∫⁻ t in Icc 0 S, (ENNReal.ofReal (b*η) +
      ENNReal.ofReal a * eLpNorm (fun y => f (t,y)) 2 volume) ^ 2 ≤
        ENNReal.ofReal (massCost a b E * η^2) := by
  have h₁ := pow_le_pow_left' hF 2
  refine (time_mass hS fun t => eLpNorm (fun y => f (t,y)) 2 volume).trans ?_
  rw [AngularGradient.slab_square hf]
  refine (add_le_add le_rfl (mul_le_mul' le_rfl h₁)).trans_eq ?_
  rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_pow ha,
    ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul zero_le_two,← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    massCost]
  congr 1
  ring

/-- The constant of the two norms on a face. -/
def faceCost {K : ℝ} (T : Thresholds K) (a b E : ℝ) : ℝ :=
  1 + sectionCost T^2 * massCost a b E +
    (1 + 2*sixCost^6*sectionCost T^4*b^4*(2*columnCost)^2 * massCost a b E)

theorem faceCost_pos {K : ℝ} (T : Thresholds K) (a b E : ℝ) : 0 < faceCost T a b E := by
  have h₁ := massCost_nonneg a b E
  have h₂ := sixCost_pos
  have h₃ := sectionCost_nonneg T
  unfold faceCost
  positivity

/-- The two norms on a face of a function that is dominated on every cut by a solution of the block
equation whose source has entries with common bounds. -/
theorem Prepared.face_norms {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) {v : ℝ} {θ : Sphere} {a b E : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hE : 0 ≤ E) {f : ℝ × X → ℝ} (hf : ContinuousOn f (ClosedData.cylinder 0 S X))
    (hF : eLpNorm f 2 (slab S) ≤ ENNReal.ofReal (E*η)) {g : ℝ × Space → ℝ}
    (hg : ContinuousOn (g ∘ (D.face v θ).Φ) (ClosedData.cylinder 0 S X))
    {Y l : Time S → X → W₂} (hd : ∀ t, D.InDomain v θ t (Y t))
    (he : ∀ t y, shifted (D.cut v θ t) (Y t) y = l t y)
    {r : Time S → Word 2 ⊕ Fin 2 → X → ℝ}
    (hr : ∀ t k, Entry (fun y => f (t.val,y)) (r t k) a (b*η))
    (hl : ∀ t y, l t y = ∑ k, (r t k y : ℂ) • columns k)
    (hgY : ∀ (t : Time S) y, ‖g ((D.face v θ).Φ (t.val,y))‖ ≤ ‖Y t y‖) :
    (D.face v θ).bulk 2 g + (D.face v θ).bulk 6 g ≤ ENNReal.ofReal (faceCost T a b E * η) := by
  have hη := D.size.1
  have hs := sectionCost_nonneg T
  have hM := massCost_nonneg a b E
  have h₆ := sixCost_pos.le
  have hm := comparison_mass D.le_one ha hb hE hη hf hF
  have hn (t : Time S) := InDomain.norms (hd t) (he t) (hr t) (hl t)
  have ht (t : Time S) (p : ℝ≥0∞) :
      (D.face v θ).leaf p g t.val ≤ eLpNorm (Y t) p (D.cut v θ t).area := by
    have h₁ : (D.cut v θ t).area = (D.face v θ).setting.area t.val :=
      Massive.atTime_area (D.face v θ).setting t
    rw [Face.leaf,h₁]
    exact eLpNorm_mono_ae (.of_forall fun y => hgY t y)
  have k₂ : (D.face v θ).bulk 2 g ^ 2 ≤
      ENNReal.ofReal (sectionCost T^2 * massCost a b E * η^2) := by
    have h₁ := (D.face v θ).bulk_power hg two_ne_zero
    simp only [Nat.cast_ofNat] at h₁
    have h₂ (t : ℝ) (h : t ∈ Icc 0 S) : (D.face v θ).leaf 2 g t ^ 2 ≤
        ENNReal.ofReal (sectionCost T) ^ 2 * (ENNReal.ofReal (b*η) +
          ENNReal.ofReal a * eLpNorm (fun y => f (t,y)) 2 volume) ^ 2 :=
      (pow_le_pow_left' ((ht ⟨t,h⟩ 2).trans (hn ⟨t,h⟩).1) 2).trans_eq (mul_pow _ _ 2)
    rw [h₁]
    refine (setLIntegral_mono' measurableSet_Icc h₂).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    refine (mul_le_mul' le_rfl hm).trans_eq ?_
    rw [← ENNReal.ofReal_pow hs,← ENNReal.ofReal_mul (pow_nonneg hs 2),mul_assoc]
  have k₆ : (D.face v θ).bulk 6 g ^ 6 ≤ ENNReal.ofReal
      (2*sixCost^6*sectionCost T^4*b^4*(2*columnCost)^2 * massCost a b E * η^6) := by
    have h₁ := (D.face v θ).bulk_power hg (n := 6) (by norm_num)
    simp only [Nat.cast_ofNat] at h₁
    have h₂ (t : ℝ) (h : t ∈ Icc 0 S) : (D.face v θ).leaf 6 g t ^ 6 ≤
        ENNReal.ofReal (2 * sixCost^6 * sectionCost T^4 * (b*η)^4 * (2*columnCost)^2) *
          (ENNReal.ofReal (b*η) +
            ENNReal.ofReal a * eLpNorm (fun y => f (t,y)) 2 volume) ^ 2 :=
      (pow_le_pow_left' (ht ⟨t,h⟩ 6) 6).trans (hn ⟨t,h⟩).2
    rw [h₁]
    refine (setLIntegral_mono' measurableSet_Icc h₂).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl hm).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  refine (add_le_add (AngularGradient.root_le two_ne_zero (by positivity) hη k₂)
    (AngularGradient.root_le (by norm_num) (by positivity) hη k₆)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),faceCost]
  congr 1
  ring

end Curvature.Optical.MassiveShear
