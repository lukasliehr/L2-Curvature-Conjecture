import Curvature.AngularCutoff.Chord
import Curvature.Dispersive.Phase.Angular
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sublevels on the round sphere

Proposition `st:curved:sublevel`. A function whose angular derivative is close to the one of a
height function has sublevels of the expected area. The estimate is integrated along the
meridians through the maximum.
-/

open Set Module Manifold MeasureTheory Metric
open scoped Manifold Topology ContDiff RealInnerProductSpace Real ENNReal
noncomputable section

namespace Curvature.Dispersive.Sublevel

open Angular (Sphere Space σ planeAt)
open AngularCutoff.Chord
open Initial.CapArea (Frame frame)

/-- A function with maximum `m` at `α` whose derivatives are close to `(ℓ+m)v·α`. -/
structure Bound (G : Sphere → ℝ) (α : Sphere) (m ℓ : ℝ) : Prop where
  smooth : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) 1 G
  value : G α = m
  max : ∀ w, G w ≤ m
  pos : 0 < ℓ
  gradient : ∀ (w : Sphere) (v : planeAt w), ‖v‖ = 1 →
    |angularD G w v - (ℓ + m) * ⟪v.val,α.val⟫| ≤ (ℓ * ‖w.val - α.val‖ + |m|) / 12

variable {G : Sphere → ℝ} {α : Sphere} {m ℓ r : ℝ} (B : Bound G α m ℓ) (E : Frame α) (φ : ℝ)

section Meridian

/-- The curve in the angle at fixed azimuth has the expected velocity. -/
theorem meridian_velocity (s : ℝ) : HasDerivAt (fun s => (angular E (s,φ)).val)
    (-Real.sin s • α.val + Real.cos s • ray E φ) s := by
  simp only [angular_coe]
  exact ((Real.hasDerivAt_cos s).smul_const _).add ((Real.hasDerivAt_sin s).smul_const _)

theorem meridian_smooth : ContDiff ℝ ∞ (fun s => (angular E (s,φ)).val) :=
  (angular_smooth E).comp (contDiff_id.prodMk contDiff_const)

theorem dist_sq (s : ℝ) : ‖(angular E (s,φ)).val - α.val‖ ^ 2 = 2 * (1 - Real.cos s) := by
  rw [norm_sub_sq_real,norm_eq_of_mem_sphere,norm_eq_of_mem_sphere,real_inner_comm,
    angular_height]
  ring

theorem angular_zero : angular E (0,φ) = α := by
  refine Subtype.ext ?_
  rw [angular_coe,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero]

/-- The meridians cover the sphere. -/
theorem meridians (w : Sphere) : ∃ s ∈ Icc 0 π, ∃ φ, angular E (s,φ) = w := by
  by_cases hw : w ∈ omitted E
  · rw [omitted_eq] at hw
    obtain ⟨s,hs,h⟩ := hw
    exact ⟨s,hs,0,h⟩
  · obtain ⟨h₁,h₂⟩ := angular_coordinates E hw
    exact ⟨_,Ioo_subset_Icc_self h₁.1,_,h₂⟩

include B

/-- The derivative along a meridian. -/
theorem meridian_deriv (s : ℝ) : ∃ y, HasDerivAt (fun s => G (angular E (s,φ))) y s ∧
    |y + (ℓ + m) * Real.sin s| ≤ (ℓ * ‖(angular E (s,φ)).val - α.val‖ + |m|) / 12 := by
  let c : ℝ → Sphere := fun s => angular E (s,φ)
  have hc : ContMDiff 𝓘(ℝ,ℝ) (𝓡 2) 1 c :=
    Angular.sphere_curve_contMDiff ((meridian_smooth E φ).of_le (by simp))
  let v : planeAt (c s) := Angular.identifyPlane (c s) (Angular.sphereVelocity c s)
  have hv : v.val = -Real.sin s • α.val + Real.cos s • ray E φ :=
    (Angular.tangentIncl_velocity hc s).trans (meridian_velocity E φ s).deriv
  have h₁ : ⟪v.val,α.val⟫ = -Real.sin s := by
    rw [hv,inner_add_left,real_inner_smul_left,real_inner_smul_left,centre_self,
      real_inner_comm,ray_inner]
    ring
  have h₂ : ‖v‖ = 1 := by
    have h : ‖v.val‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq,hv]
      simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
        ray_self,centre_self,ray_inner,real_inner_comm α.val (ray E φ)]
      linear_combination Real.sin_sq_add_cos_sq s
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (h.trans (one_pow 2).symm)
  have h₃ : HasDerivAt (G ∘ c) (angularD G (c s) v) s := by
    have h := ((contMDiff_iff_contDiff.mp (B.smooth.comp hc)).differentiable one_ne_zero
      s).hasDerivAt
    rwa [Angular.deriv_comp_sphere hc B.smooth,← angularD_apply] at h
  refine ⟨_,h₃,?_⟩
  have h₄ := B.gradient (c s) v h₂
  rw [h₁] at h₄
  convert h₄ using 2
  ring

/-- The height estimate on a meridian, both poles included. -/
theorem height {s : ℝ} (hs : s ∈ Icc 0 π) :
    |G (angular E (s,φ)) - (m - (ℓ + m) * (1 - Real.cos s))| ≤
      (ℓ * (1 - Real.cos s) + |m|) / 3 := by
  choose y hy hb using meridian_deriv B E φ
  let d : ℝ := ‖(angular E (s,φ)).val - α.val‖
  have hd : 0 ≤ d := norm_nonneg _
  have hd₂ : d ^ 2 = 2 * (1 - Real.cos s) := dist_sq E φ s
  have hψ (a : ℝ) : HasDerivAt (fun a => G (angular E (a,φ)) + (ℓ + m) * (1 - Real.cos a))
      (y a + (ℓ + m) * Real.sin a) a := by
    have h := ((Real.hasDerivAt_cos a).const_sub 1).const_mul (ℓ + m)
    rw [neg_neg] at h
    exact (hy a).fun_add h
  have hC (a : ℝ) (ha : a ∈ Icc 0 s) :
      ‖y a + (ℓ + m) * Real.sin a‖ ≤ (ℓ * d + |m|) / 12 := by
    refine (hb a).trans ?_
    have h₁ : ‖(angular E (a,φ)).val - α.val‖ ≤ d := by
      refine (sq_le_sq₀ (norm_nonneg _) hd).mp ?_
      rw [hd₂,dist_sq]
      have := Real.cos_le_cos_of_nonneg_of_le_pi ha.1 hs.2 ha.2
      linarith
    have := mul_le_mul_of_nonneg_left h₁ B.pos.le
    linarith
  have h₁ := (convex_Icc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a _ => (hψ a).hasDerivWithinAt) hC (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
  rw [angular_zero,B.value,Real.cos_zero,sub_self,mul_zero,add_zero,sub_zero,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg hs.1] at h₁
  have h₂ : s ≤ 2 * d := by
    have h := angle_le α (angular E (s,φ))
    rw [angular_angle E (p := (s,φ)) hs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) hd)
  have h₃ : s ≤ 4 := hs.2.trans Real.pi_le_four
  have h₄ : (ℓ * d + |m|) / 12 * s ≤ (ℓ * (1 - Real.cos s) + |m|) / 3 := by
    have h₅ : ℓ * d * s ≤ ℓ * d * (2 * d) :=
      mul_le_mul_of_nonneg_left h₂ (mul_nonneg B.pos.le hd)
    have h₆ : |m| * s ≤ |m| * 4 := mul_le_mul_of_nonneg_left h₃ (abs_nonneg m)
    have h₇ : ℓ * d * (2 * d) = 4 * (ℓ * (1 - Real.cos s)) := by
      linear_combination 2 * ℓ * hd₂
    linarith
  refine (le_of_eq (congrArg abs ?_)).trans (h₁.trans h₄)
  ring

/-- For a small maximum the sublevel lies in a cap. -/
theorem cap (hr : 0 < r) (hm : m ≤ 3 * r) :
    {w | |G w| ≤ r} ⊆ closedBall α √(15 * r / ℓ) := by
  intro w hw
  obtain ⟨s,hs,φ,rfl⟩ := meridians (frame α) w
  have h₁ := abs_le.mp (show |G (angular (frame α) (s,φ))| ≤ r from hw)
  have h₂ := abs_le.mp (height B (frame α) φ hs)
  have h₃ : |m| ≤ 3 * r := abs_le.mpr ⟨by linarith [B.max (angular (frame α) (s,φ))],hm⟩
  have h₄ := Real.neg_one_le_cos s
  have h₅ := Real.cos_le_one s
  have h₆ : m * Real.cos s ≤ |m| :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨h₄,h₅⟩)))
  have h₇ : 2 * (1 - Real.cos s) ≤ 15 * r / ℓ := by
    rw [le_div_iff₀ B.pos]
    nlinarith [h₁.1,h₂.2]
  rw [mem_closedBall,Subtype.dist_eq,dist_eq_norm]
  refine Real.le_sqrt_of_sq_le ?_
  rwa [dist_sq]

variable {E φ}

/-- The range of heights of the sublevel for a large maximum. -/
theorem heights (hr : 0 < r) (hm : 3 * r < m) {s : ℝ} (hs : s ∈ Icc 0 π)
    (hG : |G (angular E (s,φ))| ≤ r) :
    m / (ℓ + m) / 4 ≤ 1 - Real.cos s ∧ 1 - Real.cos s ≤ 5/3 := by
  have hp := B.pos
  have hm₀ : 0 < m := by linarith
  have h₁ := abs_le.mp hG
  have h₂ := abs_le.mp (height B E φ hs)
  rw [abs_of_pos hm₀] at h₂
  have h₃ := Real.cos_le_one s
  constructor
  · rw [div_div,div_le_iff₀ (by positivity)]
    nlinarith [h₁.2,h₂.1]
  · by_contra h
    push Not at h
    nlinarith [h₁.1,h₂.2]

/-- In this range the function decreases along the meridian. -/
theorem decreasing (hm : 0 < m) {s : ℝ} (hs : s ∈ Icc 0 π)
    (h₁ : m / (ℓ + m) / 4 ≤ 1 - Real.cos s) (h₂ : 1 - Real.cos s ≤ 5/3) {y : ℝ}
    (hy : |y + (ℓ + m) * Real.sin s| ≤ (ℓ * ‖(angular E (s,φ)).val - α.val‖ + |m|) / 12) :
    y ≤ -((ℓ + m) * Real.sin s / 2) := by
  have hp := B.pos
  have hs₀ := Real.sin_nonneg_of_mem_Icc hs
  have hsq := Real.sin_sq_add_cos_sq s
  have hd := dist_sq E φ s
  set d := ‖(angular E (s,φ)).val - α.val‖
  have hd₀ : 0 ≤ d := norm_nonneg _
  set q := m / (ℓ + m) with hq
  have hlm : 0 < ℓ + m := by linarith
  have hq₀ : 0 < q := div_pos hm hlm
  have hq₁ : q ≤ 1 := (div_le_one hlm).mpr (by linarith)
  have hqm : (ℓ + m) * q = m := mul_div_cancel₀ _ hlm.ne'
  have h₃ : (d + q) ^ 2 ≤ (6 * Real.sin s) ^ 2 := by
    nlinarith [sq_nonneg (d - q),mul_nonneg hq₀.le (sub_nonneg.mpr hq₁)]
  have h₄ : d + q ≤ 6 * Real.sin s :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp h₃
  have h₅ : ℓ * d + |m| ≤ (ℓ + m) * (d + q) := by
    rw [abs_of_pos hm]
    nlinarith [mul_nonneg hm.le hd₀]
  have h₆ := mul_le_mul_of_nonneg_left h₄ hlm.le
  linarith [(abs_le.mp hy).2]

/-- The inner integral over one meridian. -/
theorem inner_le (hr : 0 < r) (hm : 3 * r < m) :
    ∫⁻ s in Ioo 0 π, {s | |G (angular E (s,φ))| ≤ r}.indicator
      (fun s => ENNReal.ofReal (Real.sin s)) s ≤ ENNReal.ofReal (4 * r / (ℓ + m)) := by
  have hp := B.pos
  have hm₀ : 0 < m := by linarith
  have hlm : 0 < ℓ + m := by linarith
  choose y hy hb using meridian_deriv B E φ
  have hcont : Continuous fun s => G (angular E (s,φ)) :=
    continuous_iff_continuousAt.mpr fun s => (hy s).continuousAt
  let K : Set ℝ := Icc 0 π ∩ {s | |G (angular E (s,φ))| ≤ r}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_le hcont.abs continuous_const)
  rcases K.eq_empty_or_nonempty with h₀ | h₀
  · refine (setLIntegral_eq_zero measurableSet_Ioo fun s hs => ?_).trans_le zero_le
    refine indicator_of_notMem (fun h => ?_) _
    exact (h₀ ▸ (⟨Ioo_subset_Icc_self hs,h⟩ : s ∈ K) : s ∈ (∅ : Set ℝ))
  obtain ⟨a,ha,ha'⟩ := hK.exists_isLeast h₀
  obtain ⟨b,hb₁,hb'⟩ := hK.exists_isGreatest h₀
  have hab : a ≤ b := ha' hb₁
  have h₁ : ∀ s ∈ Icc a b, s ∈ Icc 0 π := fun s hs => ⟨ha.1.1.trans hs.1,hs.2.trans hb₁.1.2⟩
  have hanti : AntitoneOn (fun s => G (angular E (s,φ)) - (ℓ + m) / 2 * Real.cos s) (Icc a b) := by
    have hd (s : ℝ) : HasDerivAt (fun s => G (angular E (s,φ)) - (ℓ + m) / 2 * Real.cos s)
        (y s - (ℓ + m) / 2 * -Real.sin s) s :=
      (hy s).fun_sub ((Real.hasDerivAt_cos s).const_mul _)
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt).continuousOn
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    have hs' := interior_subset hs
    have h₂ := (heights B hr hm ha.1 ha.2).1
    have h₃ := (heights B hr hm hb₁.1 hb₁.2).2
    have h₄ := Real.cos_le_cos_of_nonneg_of_le_pi ha.1.1 (h₁ s hs').2 hs'.1
    have h₅ := Real.cos_le_cos_of_nonneg_of_le_pi (h₁ s hs').1 hb₁.1.2 hs'.2
    have h₆ := decreasing B hm₀ (h₁ s hs') (by linarith) (by linarith) (hb s)
    rw [(hd s).deriv]
    linarith
  have h₂ := hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have h₃ : Real.cos a - Real.cos b ≤ 4 * r / (ℓ + m) := by
    rw [le_div_iff₀ hlm]
    have h₄ := (abs_le.mp (show |G (angular E (a,φ))| ≤ r from ha.2)).2
    have h₅ := (abs_le.mp (show |G (angular E (b,φ))| ≤ r from hb₁.2)).1
    simp only at h₂
    linarith
  calc _ ≤ ∫⁻ s in Ioo 0 π, (Icc a b).indicator (fun s => ENNReal.ofReal (Real.sin s)) s := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
        by_cases h : |G (angular E (s,φ))| ≤ r
        · have hs' : s ∈ K := ⟨Ioo_subset_Icc_self hs,h⟩
          rw [indicator_of_mem (s := Icc a b) ⟨ha' hs',hb' hs'⟩]
          exact indicator_le_self _ _ _
        · rw [indicator_of_notMem (s := {s | |G (angular E (s,φ))| ≤ r}) h]
          exact zero_le
    _ ≤ ∫⁻ s, (Icc a b).indicator (fun s => ENNReal.ofReal (Real.sin s)) s :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ s in Icc a b, ENNReal.ofReal (Real.sin s) := lintegral_indicator measurableSet_Icc _
    _ = ENNReal.ofReal (∫ s in Icc a b, Real.sin s) := by
        refine (ofReal_integral_eq_lintegral_ofReal
          (Real.continuous_sin.continuousOn.integrableOn_Icc) ?_).symm
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact Real.sin_nonneg_of_mem_Icc (h₁ s hs)
    _ = ENNReal.ofReal (Real.cos a - Real.cos b) := by
        rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,integral_sin]
    _ ≤ _ := ENNReal.ofReal_le_ofReal h₃

/-- The area for a large maximum. -/
theorem area_le (hr : 0 < r) (hm : 3 * r < m) :
    σ {w | |G w| ≤ r} ≤ ENNReal.ofReal (8 * π * r / (ℓ + m)) := by
  have hp := B.pos
  have hlm : 0 < ℓ + m := by linarith
  let E := frame α
  have hS : MeasurableSet {w : Sphere | |G w| ≤ r} :=
    (isClosed_le B.smooth.continuous.abs continuous_const).measurableSet
  have hS' : MeasurableSet {p : ℝ × ℝ | |G (angular E p)| ≤ r} :=
    (angular_continuous E).measurable hS
  have hf : Measurable ({p : ℝ × ℝ | |G (angular E p)| ≤ r}.indicator
      fun p => ENNReal.ofReal (Real.sin p.1)) :=
    (Real.continuous_sin.measurable.comp measurable_fst).ennreal_ofReal.indicator hS'
  rw [← angle_density E,Measure.map_apply (angular_continuous E).measurable hS]
  change angleMeasure {p : ℝ × ℝ | |G (angular E p)| ≤ r} ≤ _
  rw [angleMeasure,withDensity_apply _ hS',← lintegral_indicator hS',rectangle,
    Measure.volume_eq_prod,← Measure.prod_restrict,lintegral_prod_symm' _ hf]
  calc _ ≤ ∫⁻ _ in Ioo 0 (2 * π), ENNReal.ofReal (4 * r / (ℓ + m)) :=
        lintegral_mono fun φ => inner_le B (E := E) (φ := φ) hr hm
    _ = ENNReal.ofReal (4 * r / (ℓ + m)) * ENNReal.ofReal (2 * π) := by
        rw [setLIntegral_const,Real.volume_Ioo,sub_zero]
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- Proposition `st:curved:sublevel`. -/
theorem sublevel (hr : 0 < r) :
    σ.real {w | |G w| ≤ r} ≤ min (4 * π) (15 * π * r / ℓ) := by
  have hp := B.pos
  refine le_min ((measureReal_mono (subset_univ _)).trans_eq Angular.sphere_mass) ?_
  have hx : 0 ≤ 15 * r / ℓ := by positivity
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rcases le_or_gt m (3 * r) with hm | hm
  · refine (measure_mono (cap B hr hm)).trans ?_
    rw [(caps α (Real.sqrt_nonneg _)).2,Real.sq_sqrt hx]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (min_le_left _ _)
      Real.pi_pos.le).trans_eq ?_)
    ring
  · refine (area_le B hr hm).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (div_le_div_of_nonneg_left (by positivity) hp (by linarith)).trans ?_
    refine div_le_div_of_nonneg_right ?_ hp.le
    nlinarith [mul_pos Real.pi_pos hr]

end Meridian

end Curvature.Dispersive.Sublevel
