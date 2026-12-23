import Curvature.Optical.Buffer.HalfIncrements

/-!
# Half-order angular comparison on a target face

Lemma `st:a19-half-sector:scalar`. The three increments compare a family at the angle `Γ(h)` with
an average at ω over `0 ≤ r ≤ h²`. The same average serves for h and `h/2`, so the change from
`Γ(h)` to `Γ(h/2)` is at most a multiple of `√h` in `L²`. A dyadic sum and Fatou's lemma reach ω.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt roundAngle)
open AngularGeometry AngularGeometry.NormalSlab
open Dispersive (angularD)
open Metric (closedBall)
open NormalizedPhase (AngularBasis)
open PhaseSlab (sectionArea face)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-- The constant of the averaged comparison. -/
def stepConst (Λ I₀ R : ℝ) : ℝ := 11328 * √(shiftWidth Λ I₀ R)

namespace BufferInput

variable {S Λ I₀ C η R : ℝ} (Q : BufferInput S Λ 2 I₀ C η R) {θ ν : Sphere} (H : ShortPair θ ν)
    {a : AngularBasis θ} (v : ℝ) {f : ℝ × Space → Sphere → ℝ} (hf : SlabScalar S f) {K : ℝ}
    (hK : 0 ≤ K)

theorem stepConst_nonneg : 0 ≤ stepConst Λ I₀ R := by
  rw [stepConst]
  positivity

/-- The starting points of the target face. -/
theorem startPoint_continuous (a : AngularBasis θ) :
    Continuous fun q : Icc (0:ℝ) S × R₂ => Q.chart a (q.1.val,(v,q.2)) :=
  (Q.charts.chart_smooth a).smooth.continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
    fun q => ⟨q.1.2,mem_univ _⟩

include hf hK

section Step

variable {h : ℝ} (hh : h ∈ Ioc (0:ℝ) 1) {Z : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (D : Displacement Q.toBufferSlab a (H.arc h) h Z)
    (hT : ∀ s ∈ Icc 0 h, ∀ w, ∫⁻ p, ‖tanSize Q.toBufferSlab f (H.arc s) p‖ₑ^2
      ∂face Q.phase w (H.arc s) ≤ ENNReal.ofReal K^2)
    (hA : ∀ s ∈ Icc 0 h, ∀ w, ∫⁻ p, ‖angularD (f p) (H.arc s)‖ₑ^2
      ∂face Q.phase w (H.arc s) ≤ ENNReal.ofReal K^2)
include hh D hT hA

/-- The comparison of `f` at the angle `Γ(h)` with the averaged values at ω. -/
theorem averaged_step :
    eLpNorm (fun z => f (z.1.1.val,Q.chart a (z.1.1.val,(v,z.1.2))) (H.arc h) -
        f (z.1.1.val,Q.chart a (z.1.1.val,(v+z.2,z.1.2))) θ) 2 (Q.average a v (h^2)) ≤
      ENNReal.ofReal (stepConst Λ I₀ R * (h*√h) * K) := by
  have h1 := Q.path_increment H hh.1 D v hf hK (hT h (right_mem_Icc.mpr hh.1.le))
  have h2 := Q.angle_increment H hh.1 D v hf hK hA
  have h3 := Q.section_increment H hh.1 D v hf hK (fun w => by
    have h4 := hT 0 (left_mem_Icc.mpr hh.1.le) w
    rwa [H.arc_zero] at h4)
  have hx := D.end_continuous Q.charts v
  have hs := (Q.startPoint_continuous v a).comp
    (continuous_fst : Continuous fun z : (Icc (0:ℝ) S × R₂) × ℝ => z.1)
  have hl : Continuous fun z : (Icc (0:ℝ) S × R₂) × ℝ => Q.chart a (z.1.1.val,(v+z.2,z.1.2)) :=
    (Q.charts.chart_smooth a).smooth.continuousOn.comp_continuous
      ((continuous_subtype_val.comp time_continuous).prodMk ((continuous_const.add
        continuous_snd).prodMk (continuous_snd.comp continuous_fst))) fun z => ⟨z.1.1.2,mem_univ _⟩
  have m1 := slab_along (hf.borel (H.arc h)) time_continuous hx
  have m2 := slab_along (hf.borel (H.arc h)) time_continuous hs
  have m3 := slab_along (hf.borel θ) time_continuous hx
  have m4 := slab_along (hf.borel θ) time_continuous hl
  rw [← eLpNorm_neg] at h1
  have h4 := (eLpNorm_add_le (m1.sub m3).aestronglyMeasurable (m3.sub m4).aestronglyMeasurable
    one_le_two).trans (add_le_add h2 h3)
  have h5 := (eLpNorm_add_le (m1.sub m2).neg.aestronglyMeasurable
    ((m1.sub m3).add (m3.sub m4)).aestronglyMeasurable one_le_two).trans (add_le_add h1 h4)
  refine (eLpNorm_congr_ae (.of_forall fun z => ?_)).trans_le (h5.trans ?_)
  · simp only [Pi.add_apply,Pi.neg_apply,Pi.sub_apply,Function.comp_apply]
    ring
  · have hc : 1 ≤ √(shiftWidth Λ I₀ R) := Real.one_le_sqrt.mpr (by
      rw [shiftWidth]
      linarith [Q.constants_pos.1])
    have h6 : h^2 ≤ h*√h := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by nlinarith [hh.1,hh.2])) hh.1.le
    have h7 : 0 ≤ h*√h := mul_nonneg hh.1.le (Real.sqrt_nonneg h)
    rw [← ENNReal.ofReal_add (by have := hh.1; positivity) (by positivity),
      ← ENNReal.ofReal_add (by have := hh.1; positivity) (by have := hh.1; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h8 : 2944 * h^2 * K ≤ 2944 * √(shiftWidth Λ I₀ R) * (h*√h) * K := by
      refine mul_le_mul_of_nonneg_right ?_ hK
      nlinarith [mul_le_mul_of_nonneg_right hc h7]
    rw [stepConst]
    linarith

/-- The change from the angle `Γ(h)` to `Γ(h/2)` at the starting points. -/
theorem half_step {Z' : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (D' : Displacement Q.toBufferSlab a (H.arc (h/2)) (h/2) Z') :
    eLpNorm (fun q => f (q.1.val,Q.chart a (q.1.val,(v,q.2))) (H.arc h) -
        f (q.1.val,Q.chart a (q.1.val,(v,q.2))) (H.arc (h/2))) 2 (Q.start a v) ≤
      ENNReal.ofReal (4 * stepConst Λ I₀ R * √h * K) := by
  have hh0 := hh.1
  have hc := stepConst_nonneg (Λ := Λ) (I₀ := I₀) (R := R)
  have hsub : ∀ s ∈ Icc 0 (h/2), s ∈ Icc 0 h := fun s hs => ⟨hs.1,by linarith [hs.2]⟩
  have h1 := Q.averaged_step H v hf hK hh D hT hA
  have h2 := Q.averaged_step H v hf hK (h := h/2) ⟨by linarith,by linarith [hh.2]⟩ D'
    (fun s hs => hT s (hsub s hs)) (fun s hs => hA s (hsub s hs))
  have hm : Q.average a v ((h/2)^2) ≤ Q.average a v (h^2) :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Icc_subset_Icc_right (by nlinarith)) le_rfl)
  have h3 := (eLpNorm_mono_measure _ hm).trans h1
  have hs := (Q.startPoint_continuous v a).comp
    (continuous_fst : Continuous fun z : (Icc (0:ℝ) S × R₂) × ℝ => z.1)
  have hl : Continuous fun z : (Icc (0:ℝ) S × R₂) × ℝ => Q.chart a (z.1.1.val,(v+z.2,z.1.2)) :=
    (Q.charts.chart_smooth a).smooth.continuousOn.comp_continuous
      ((continuous_subtype_val.comp time_continuous).prodMk ((continuous_const.add
        continuous_snd).prodMk (continuous_snd.comp continuous_fst))) fun z => ⟨z.1.1.2,mem_univ _⟩
  have m1 (α : Sphere) := slab_along (hf.borel α) time_continuous hs
  have m2 := slab_along (hf.borel θ) time_continuous hl
  have h4 := (eLpNorm_sub_le ((m1 (H.arc h)).sub m2).aestronglyMeasurable
    ((m1 (H.arc (h/2))).sub m2).aestronglyMeasurable one_le_two).trans (add_le_add h3 h2)
  obtain ⟨g,hg⟩ : ∃ g : (Icc (0:ℝ) S × R₂) → ℝ, g = fun q =>
    f (q.1.val,Q.chart a (q.1.val,(v,q.2))) (H.arc h) -
      f (q.1.val,Q.chart a (q.1.val,(v,q.2))) (H.arc (h/2)) := ⟨_,rfl⟩
  have hgm : Measurable g := hg ▸
    (slab_along (hf.borel (H.arc h)) continuous_fst (Q.startPoint_continuous v a)).sub
      (slab_along (hf.borel (H.arc (h/2))) continuous_fst (Q.startPoint_continuous v a))
  have h5 : eLpNorm (fun z : (Icc (0:ℝ) S × R₂) × ℝ => g z.1) 2 (Q.average a v ((h/2)^2)) ≤
      ENNReal.ofReal (h/2 * (4 * stepConst Λ I₀ R * √h * K)) := by
    refine (eLpNorm_congr_ae (.of_forall fun z => ?_)).trans_le (h4.trans ?_)
    · simp only [hg,Pi.sub_apply,Function.comp_apply]
      ring
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h6 : √(h/2) ≤ √h := Real.sqrt_le_sqrt (by linarith)
      have h7 : h/2*√(h/2) ≤ h*√h :=
        mul_le_mul (by linarith) h6 (Real.sqrt_nonneg _) hh0.le
      have h8 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 hc) hK
      linarith
  rw [← hg]
  have h6 : eLpNorm (fun z : (Icc (0:ℝ) S × R₂) × ℝ => g z.1) 2 (Q.average a v ((h/2)^2))^2 =
      ENNReal.ofReal ((h/2)^2) * eLpNorm g 2 (Q.start a v)^2 := by
    rw [norm_sq,norm_sq]
    refine (lintegral_prod _ ((hgm.comp measurable_fst).enorm.pow_const 2).aemeasurable).trans ?_
    simp only [Function.comp_apply,setLIntegral_const,Real.volume_Icc,sub_zero]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,mul_comm]
  have h7 := pow_le_pow_left' h5 2
  rw [h6,← ENNReal.ofReal_pow (by positivity),mul_pow,ENNReal.ofReal_mul (by positivity)] at h7
  have h8 := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top).mp h7
  rw [ENNReal.ofReal_pow (by positivity),ENNReal.pow_le_pow_left_iff two_ne_zero] at h8
  exact h8

end Step

section Dyadic

variable (hd : ‖θ.val - ν.val‖ ≤ BufferSlab.angleConst 2 Λ I₀ (3*R)) (ha : (a 1).val = arcDir θ ν)
    (hT : ∀ s ∈ Icc 0 (roundAngle θ ν), ∀ w, ∫⁻ p, ‖tanSize Q.toBufferSlab f (H.arc s) p‖ₑ^2
      ∂face Q.phase w (H.arc s) ≤ ENNReal.ofReal K^2)
    (hA : ∀ s ∈ Icc 0 (roundAngle θ ν), ∀ w, ∫⁻ p, ‖angularD (f p) (H.arc s)‖ₑ^2
      ∂face Q.phase w (H.arc s) ≤ ENNReal.ofReal K^2)
include hd ha hT hA

/-- The comparison of the angles `Γ(ℓ) = ν` and `Γ(2^{-m}ℓ)`. -/
theorem dyadic_sum (m : ℕ) :
    eLpNorm (fun q => f (q.1.val,Q.chart a (q.1.val,(v,q.2))) (H.arc (roundAngle θ ν)) -
        f (q.1.val,Q.chart a (q.1.val,(v,q.2))) (H.arc (roundAngle θ ν/2^m))) 2 (Q.start a v) ≤
      ENNReal.ofReal (16 * stepConst Λ I₀ R * K *
        (√(roundAngle θ ν) - √(roundAngle θ ν/2^m))) := by
  have hl := H.angle.1
  have hl1 : roundAngle θ ν < 1/100 := Q.arc_small H hd
  have hc := mul_nonneg (stepConst_nonneg (Λ := Λ) (I₀ := I₀) (R := R)) hK
  have hm (α : Sphere) := slab_along (hf.borel α) continuous_fst (Q.startPoint_continuous v a)
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h,hh⟩ : ∃ h, h = roundAngle θ ν/2^m := ⟨_,rfl⟩
    have h1 : roundAngle θ ν/2^(m+1) = h/2 := by
      rw [hh,pow_succ,div_div]
    have h2 : 0 < h := hh ▸ by positivity
    have h3 : h ≤ roundAngle θ ν := hh ▸ div_le_self hl.le (one_le_pow₀ one_le_two)
    have hsub : ∀ s ∈ Icc 0 h, s ∈ Icc 0 (roundAngle θ ν) := fun s hs => ⟨hs.1,hs.2.trans h3⟩
    obtain ⟨Z,hZ⟩ := Q.exists_displacement H hd ha ⟨h2,h3⟩
    obtain ⟨Z',hZ'⟩ := Q.exists_displacement H hd ha (h := h/2) ⟨by linarith,by linarith⟩
    have h4 := Q.half_step H v hf hK ⟨h2,by linarith⟩ hZ (fun s hs => hT s (hsub s hs))
      (fun s hs => hA s (hsub s hs)) hZ'
    rw [← hh] at ih
    rw [h1]
    have h5 := (eLpNorm_add_le
      ((hm (H.arc (roundAngle θ ν))).sub (hm (H.arc h))).aestronglyMeasurable
      ((hm (H.arc h)).sub (hm (H.arc (h/2)))).aestronglyMeasurable one_le_two).trans
        (add_le_add ih h4)
    refine (eLpNorm_congr_ae (.of_forall fun z => ?_)).trans_le (h5.trans ?_)
    · simp only [Pi.add_apply,Pi.sub_apply]
      ring
    · have h6 : √(h/2) ≤ 3/4*√h := by
        rw [show 3/4*√h = √((3/4)^2*h) by
          rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      have h7 : √h ≤ √(roundAngle θ ν) := Real.sqrt_le_sqrt h3
      rw [← ENNReal.ofReal_add (mul_nonneg (by linarith) (by linarith))
        (by have := stepConst_nonneg (Λ := Λ) (I₀ := I₀) (R := R); positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [mul_le_mul_of_nonneg_left h6 hc]

/-- The comparison of the angles ν and ω at the starting points. -/
theorem dyadic_limit :
    eLpNorm (fun q => f (q.1.val,Q.chart a (q.1.val,(v,q.2))) ν -
        f (q.1.val,Q.chart a (q.1.val,(v,q.2))) θ) 2 (Q.start a v) ≤
      ENNReal.ofReal (16 * stepConst Λ I₀ R * K * √(roundAngle θ ν)) := by
  have hm (α : Sphere) := slab_along (hf.borel α) continuous_fst (Q.startPoint_continuous v a)
  have hc := mul_nonneg (stepConst_nonneg (Λ := Λ) (I₀ := I₀) (R := R)) hK
  have h1 : Tendsto (fun m : ℕ => roundAngle θ ν/2^m) atTop (𝓝 0) := by
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num)
      (by norm_num)).const_mul (roundAngle θ ν)
    rw [mul_zero] at h2
    refine h2.congr fun m => ?_
    rw [one_div,inv_pow,div_eq_mul_inv]
  have h2 := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) (μ := Q.start a v) (f := fun (m : ℕ)
      (q : Icc (0:ℝ) S × R₂) => f (q.1.val,Q.chart a (q.1.val,(v,q.2))) (H.arc (roundAngle θ ν)) -
        f (q.1.val,Q.chart a (q.1.val,(v,q.2))) (H.arc (roundAngle θ ν/2^m)))
    (fun m => ((hm _).sub (hm _)).aestronglyMeasurable)
    (fun q => f (q.1.val,Q.chart a (q.1.val,(v,q.2))) ν -
      f (q.1.val,Q.chart a (q.1.val,(v,q.2))) θ) (.of_forall fun q => ?_)
  · refine h2.trans ((liminf_le_liminf (.of_forall fun m =>
      Q.dyadic_sum H v hf hK hd ha hT hA m)).trans ((liminf_le_liminf (.of_forall fun m =>
        ENNReal.ofReal_le_ofReal ?_)).trans (liminf_const _).le))
    have h3 := Real.sqrt_nonneg (roundAngle θ ν/2^m)
    nlinarith
  · have h3 : ContinuousAt (fun s => f (q.1.val,Q.chart a (q.1.val,(v,q.2))) (H.arc s)) 0 :=
      (H.contDiff_along (hf.smooth q.1.val q.1.2)
        (contDiff_const (c := Q.chart a (q.1.val,(v,q.2))))).continuous.continuousAt
    have h4 := h3.tendsto.comp h1
    rw [H.arc_zero] at h4
    rw [H.arc_end]
    exact h4.const_sub _

end Dyadic

omit hK in
/-- The norm on the target face in the starting points. -/
theorem region_start (α β : Sphere) :
    Q.regionNorm (Icc 0 S ×ˢ closedBall (0:Space) (3*R)) v θ (fun p => f p α - f p β) ≤
      2 * eLpNorm (fun q => f (q.1.val,Q.chart a (q.1.val,(v,q.2))) α -
        f (q.1.val,Q.chart a (q.1.val,(v,q.2))) β) 2 (Q.start a v) := by
  have hKm : MeasurableSet (Icc (0:ℝ) S ×ˢ closedBall (0:Space) (3*R)) :=
    measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet
  have hF : Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict
      fun p => ‖f p α - f p β‖ₑ) := ((hf.borel α).sub (hf.borel β)).enorm
  obtain ⟨-,-,-,h1⟩ := BufferSlab.regionNorm_chart hKm (prod_mono subset_rfl (subset_univ _)) hF
    Q.charts a v
  have h2 := ((slab_along (hf.borel α) continuous_fst (Q.startPoint_continuous v a)).sub
    (slab_along (hf.borel β) continuous_fst (Q.startPoint_continuous v a))).enorm.pow_const 2
  have h3 := lintegral_start (μ := (volume : Measure R₂))
    (E := fun t => {y : R₂ | Q.chart a (t,(v,y)) ∈ closedBall (0:Space) (3*R)})
    (Φ := fun t y => ‖f (t,Q.chart a (t,(v,y))) α - f (t,Q.chart a (t,(v,y))) β‖ₑ^2)
    (Q.start_measurable v) h2
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero,h1,mul_pow,norm_sq]
  refine le_trans ?_ (mul_le_mul_right h3.symm.le _)
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
  have hE : MeasurableSet {y : R₂ | Q.chart a (t,(v,y)) ∈ closedBall (0:Space) (3*R)} :=
    (Metric.isClosed_closedBall.preimage (((Q.charts.chart_smooth a).spatial ht).continuous.comp
      (continuous_const.prodMk continuous_id))).measurableSet
  rw [← lintegral_const_mul' _ _ (by norm_num),← lintegral_indicator hE]
  refine lintegral_mono fun y => ?_
  beta_reduce
  by_cases hy : Q.chart a (t,(v,y)) ∈ closedBall (0:Space) (3*R)
  · rw [indicator_of_mem (show (t,Q.chart a (t,(v,y))) ∈
        Icc (0:ℝ) S ×ˢ closedBall (0:Space) (3*R) from ⟨ht,hy⟩),
      indicator_of_mem (mem_setOf_eq ▸ hy)]
    refine mul_le_mul_left ?_ _
    refine (ENNReal.ofReal_le_ofReal (Q.charts.areaDensity_bounds a ht (v,y)).2.2).trans_eq ?_
    norm_num
  · rw [indicator_of_notMem fun h4 : (t,Q.chart a (t,(v,y))) ∈
      Icc (0:ℝ) S ×ˢ closedBall (0:Space) (3*R) => hy h4.2,mul_zero]
    exact zero_le

end BufferInput
end Curvature.Optical.Buffer
