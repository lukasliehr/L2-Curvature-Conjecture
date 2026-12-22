import Curvature.Optical.PlaneEnergy.Face

/-!
# Products on rays and in the bulk

Part 11, `st:fd109-2:ray-products`. The time estimates use the literal
suprema on the full closed rays. The only measure loss in the mixed
product is the square root of the upper density bound.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Optical.PlaneEnergy

open Sharp (X slab)
open Sharp.Frame (SlabField Smooth)
open Planar (Base strip)

variable {K s : ℝ} (H : PlaneEnergy K s) {r q l : ℕ}
    {F : SlabField 0 r} {G : SlabField 0 q} {W : SlabField 0 l}

/-- A common positive constant for all six estimates. -/
theorem product_constant (hk : 1 ≤ K) : 0 < √K * √2 ∧ √K ≤ √K * √2 := by
  have hp := lt_of_lt_of_le zero_lt_one hk
  exact ⟨by positivity, le_mul_of_one_le_right (Real.sqrt_nonneg _)
    (Real.one_le_sqrt.mpr (by norm_num))⟩

private theorem measured {f : Base → ℝ} (hf : ContinuousOn f (strip s)) :
    AEStronglyMeasurable f (slab s) := by
  rw [Sharp.slab_closed]
  exact hf.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)

private theorem on_face : ∀ᵐ z ∂H.μ, z ∈ strip s := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  rw [Sharp.slab_closed]
  exact ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)

theorem bulk_upper (f : Base → ℝ) :
    eLpNorm f 2 H.ν ≤ ENNReal.ofReal (√K) * eLpNorm f 2 (slab s) := by
  have hm : H.ν ≤ H.μ := by
    have h := withDensity_mono (μ := H.μ) (f := fun z => ENNReal.ofReal (H.n z))
      (g := fun _ => 1) (H.on_face.mono fun z hz => by
        simpa using ENNReal.ofReal_le_ofReal (H.lapse z hz).2)
    simpa only [withDensity_const, one_smul] using! h
  refine (eLpNorm_mono_measure f hm).trans ?_
  simpa only [ENNReal.toReal_ofNat, Real.sqrt_eq_rpow] using!
    (Sharp.Frame.slab_norm (T := s) H.P f 2).1

theorem bulk_lower (f : Base → ℝ) :
    eLpNorm f 2 (slab s) ≤ ENNReal.ofReal (√K * √2) * eLpNorm f 2 H.ν := by
  have hn : ∀ᵐ z ∂H.μ, (2:ℝ)⁻¹ ≤ H.n z ∧ H.n z ≤ 2 :=
    H.on_face.mono fun z hz => ⟨by rw [← one_div]; exact (H.lapse z hz).1,
      (H.lapse z hz).2.trans one_le_two⟩
  have a := (Sharp.Frame.slab_norm (T := s) H.P f 2).2
  have b := (Sharp.Frame.norm_bounds (by norm_num : (0:ℝ) < 2) hn f 2).2
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_assoc]
  simp only [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow] at a b
  exact a.trans (mul_le_mul_right b _)

private theorem unit_time (hs : s ∈ Ioc 0 1) :
    eLpNorm (fun _ : ℝ => (1:ℝ)) 2 (Sharp.time s) ≤ 1 := by
  rw [eLpNorm_const' _ (by norm_num) (by simp), enorm_one, one_mul]
  exact ENNReal.rpow_le_one (Sharp.time_range hs).2 (by positivity)

private theorem mixed_product {f : Base → ℝ} (hf : ContinuousOn f (strip s))
    (hg : Smooth s G) {c : ℝ≥0∞}
    (hc : ∀ x, eLpNorm (fun t => f (t,x)) 2 (Sharp.time s) ≤ c) :
    eLpNorm (fun z => f z * H.length G z) 2 H.ν ≤
      ENNReal.ofReal (√K) * (c * H.S G) := by
  refine (H.bulk_upper _).trans (mul_le_mul_right ?_ _)
  rw [← Sharp.xt_two (u := fun z => f z * H.length G z)
    (measured (hf.mul (H.length_continuous hg))), Sharp.xt]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 (H.measurable_ray hg).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [enorm_eq_self, enorm_eq_self, mul_comm c]
  refine le_trans ?_ (mul_le_mul_right (hc x) _)
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 (RayRepresentatives.profile_memLp hf x).1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [enorm_mul, mul_comm]
  refine mul_le_mul_left ?_ _
  rw [Real.enorm_of_nonneg (show 0 ≤ H.length G (t,x) from Real.sqrt_nonneg _)]
  exact le_iSup₂_of_le t ht le_rfl

theorem bulk_S (hf : Smooth s F) :
    H.bulk F 2 ≤ ENNReal.ofReal (√K) * H.S F := by
  simpa only [one_mul] using! H.mixed_product (f := fun _ => 1) continuousOn_const hf
    (fun _ => unit_time H.time)

theorem bulk_QS (hf : Smooth s F) (hg : Smooth s G) :
    eLpNorm (fun z => H.length F z * H.length G z) 2 H.ν ≤
      ENNReal.ofReal (√K) * (H.Q F * H.S G) :=
  H.mixed_product (H.length_continuous hf) hg (fun x => le_iSup_of_le x le_rfl)

theorem four_sq (hf : Smooth s F) :
    H.bulk F 4 ^ 2 ≤ ENNReal.ofReal (√K) * (H.Q F * H.S F) := by
  have he := eLpNorm_norm_rpow (p := 2) (μ := H.ν) (H.length F) (by norm_num : (0:ℝ) < 2)
  norm_num [Real.norm_eq_abs, sq_abs, sq] at he
  rw [sq]
  exact he.symm.le.trans (H.bulk_QS hf hf)

private theorem integrated {f g : Base → ℝ} (hf : ContinuousOn f (strip s))
    (hg : ContinuousOn g (strip s)) {c : ℝ≥0∞}
    (hc : ∀ x, eLpNorm (fun t => f (t,x)) 2 (Sharp.time s) ≤ c) :
    H.I (fun z => f z * g z) ≤ ENNReal.ofReal (√K * √2) * (c * eLpNorm g 2 H.ν) := by
  rw [mul_left_comm]
  refine le_trans ?_ (mul_le_mul_right (H.bulk_lower g) _)
  rw [← Sharp.xt_two (measured hg), Sharp.xt]
  have hm : Measurable (fun x : X => eLpNorm (fun t => g (t,x)) 2 (Sharp.time s)) := by
    simp_rw [Sharp.time, ← RayRepresentatives.rayL2_eLpNorm hg]
    exact (RayRepresentatives.continuous_rayL2 H.time.1.le hg).measurable.ennreal_ofReal
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 hm.aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [enorm_eq_self]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← eLpNorm_one_eq_lintegral_enorm]
  exact (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    (RayRepresentatives.profile_memLp hg x).1 (RayRepresentatives.profile_memLp hf x).1).trans
      (mul_le_mul_left (hc x) _)

theorem I_two {g : Base → ℝ} (hg : ContinuousOn g (strip s)) :
    H.I g ≤ ENNReal.ofReal (√K * √2) * eLpNorm g 2 H.ν := by
  simpa only [one_mul] using! H.integrated (f := fun _ => 1) continuousOn_const hg
    (fun _ => unit_time H.time)

theorem I_Q (hf : Smooth s F) {g : Base → ℝ} (hg : ContinuousOn g (strip s)) :
    H.I (fun z => H.length F z * g z) ≤
      ENNReal.ofReal (√K * √2) * (H.Q F * eLpNorm g 2 H.ν) :=
  H.integrated (H.length_continuous hf) hg (fun x => le_iSup_of_le x le_rfl)

private theorem length_measured (hf : Smooth s F) :
    AEStronglyMeasurable (H.length F) H.ν := by
  have hm : AEStronglyMeasurable (H.length F) H.μ :=
    (measured (H.length_continuous hf)).mono_ac (withDensity_absolutelyContinuous _ _)
  exact hm.mono_ac (withDensity_absolutelyContinuous _ _)

theorem bulk_four (hf : Smooth s F) (hg : Smooth s G) :
    eLpNorm (fun z => H.length F z * H.length G z) 2 H.ν ≤ H.bulk F 4 * H.bulk G 4 := by
  letI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  have he := eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2)
    (H.length_measured hg) (H.length_measured hf)
  exact he

theorem I_four (hf : Smooth s F) (hg : Smooth s G) :
    H.I (fun z => H.length F z * H.length G z) ≤
      ENNReal.ofReal (√K * √2) * (H.bulk F 4 * H.bulk G 4) :=
  (H.I_two ((H.length_continuous hf).mul (H.length_continuous hg))).trans
    (mul_le_mul_right (H.bulk_four hf hg) _)

theorem I_triple (hf : Smooth s F) (hg : Smooth s G) (hw : Smooth s W) :
    H.I (fun z => H.length F z * (H.length G z * H.length W z)) ≤
      ENNReal.ofReal (√K * √2) * (H.Q F * (H.bulk G 4 * H.bulk W 4)) :=
  (H.I_Q hf ((H.length_continuous hg).mul (H.length_continuous hw))).trans
    (mul_le_mul_right (mul_le_mul_right (H.bulk_four hg hw) _) _)

end Curvature.Optical.PlaneEnergy
