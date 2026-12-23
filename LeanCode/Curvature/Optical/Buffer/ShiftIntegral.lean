import Curvature.Optical.Buffer.Shift

/-!
# The integral over one displacement

Lemma `st:sector:shift`, the integral estimate. At a fixed time the substitution in the second label
costs a factor 128, the coarea formula at a nearby angle α turns the volume into areas of the
sections of `u_α`, and only levels in an interval of length `2(B+260)h` are reached. Tonelli's
theorem in the time and the level gives the bound by the supremum over all faces.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt roundAngle)
open AngularGeometry AngularGeometry.NormalSlab
open Metric (closedBall)
open NormalData (Ψ)
open NormalizedPhase (AngularBasis label)
open PhaseSlab (sectionArea face)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

theorem plane_eta (y : R₂) : (!₂[y 0,y 1] : R₂) = y := by
  ext i
  fin_cases i <;> rfl

/-- Half the width of the levels which are reached, divided by h. -/
def shiftWidth (Λ I₀ R : ℝ) : ℝ := BufferSlab.phaseConst 2 Λ I₀ (3*R) + 260

namespace Displacement

variable {S Λ : ℝ} {B : BufferSlab S Λ} {θ : Sphere} {a : AngularBasis θ} {α : Sphere} {h : ℝ}
    {Z : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (D : Displacement B a α h Z) (hB : B.Charts 2) {t : ℝ}
    (ht : t ∈ Icc 0 S)
include D hB ht

/-- The path `x_h` is smooth. -/
theorem path_smooth (v y z : ℝ) :
    ContDiff ℝ ∞ fun r => B.targetChart a t (v+r) y (Z t v y z r) := by
  have h1 : ContDiff ℝ ∞ fun r : ℝ => (((v+r,y),Z t v y z r) : (ℝ × ℝ) × ℝ) :=
    ((contDiff_const.add contDiff_id).prodMk contDiff_const).prodMk
      ((D.contDiff ht).comp (f := fun r : ℝ => (v,y,z,r)) (by fun_prop))
  have h2 : (fun r => B.targetChart a t (v+r) y (Z t v y z r)) =
      fun r => B.chart a (t,splitLabel ((v+r,y),Z t v y z r)) := funext fun r => by
    rw [splitLabel_apply]
    rfl
  rw [h2]
  exact ((hB.targetChart_smooth a).spatial ht).comp h1

/-- Along `x_h` every phase changes at most at the rate `260/h`. -/
theorem path_phase (hh : 0 < h) (β : Sphere) (v y z : ℝ) {r : ℝ} (hr : r ∈ Icc 0 (h^2)) :
    |B.u (t,B.targetChart a t (v+r) y (Z t v y z r),β) - B.u (t,B.targetChart a t v y z,β)| ≤
      260*h := by
  have h1 (r : ℝ) : HasDerivAt (fun r => B.u (t,B.targetChart a t (v+r) y (Z t v y z r),β))
      (fderiv ℝ (fun x => B.u (t,x,β)) (B.targetChart a t (v+r) y (Z t v y z r))
        (deriv (fun r => B.targetChart a t (v+r) y (Z t v y z r)) r)) r :=
    ((hB.phase_smooth ht β).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
      ((D.path_smooth hB ht v y z).differentiable (by simp) r).hasDerivAt
  have h2 := (convex_Icc 0 r).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2*(130/h))
    (fun r _ => (h1 r).hasDerivWithinAt) (fun r _ => (hB.phase_fderiv_le ht β _ _).trans
      (mul_le_mul_of_nonneg_left (D.speed t ht v y z r) zero_le_two))
    (left_mem_Icc.mpr hr.1) (right_mem_Icc.mpr hr.1)
  rw [D.start t ht,add_zero,sub_zero,Real.norm_eq_abs,Real.norm_of_nonneg hr.1] at h2
  refine h2.trans ?_
  rw [mul_div_assoc',div_mul_eq_mul_div,div_le_iff₀ hh]
  nlinarith [hr.2]

end Displacement

namespace BufferInput

variable {S Λ I₀ C η R : ℝ} (Q : BufferInput S Λ 2 I₀ C η R) {θ ν : Sphere} (H : ShortPair θ ν)
    {a : AngularBasis θ} {h : ℝ} (hh : 0 < h) {Z : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (D : Displacement Q.toBufferSlab a (H.arc h) h Z) {s : ℝ} (hs : s ∈ Icc 0 h) (v : ℝ)
include hh D hs

/-- From a point of `K` at the level v the path stays near this level of `u_α`. -/
theorem shift_level {t : ℝ} (ht : t ∈ Icc 0 S) {y : R₂}
    (hy : Q.chart a (t,(v,y)) ∈ closedBall (0:Space) (3*R)) {r : ℝ} (hr : r ∈ Icc 0 (h^2)) :
    |Q.u (t,Q.targetChart a t (v+r) (y 0) (Z t v (y 0) (y 1) r),H.arc s) - v| ≤
      shiftWidth Λ I₀ R * h := by
  have h1 := D.path_phase Q.charts ht hh (H.arc s) v (y 0) (y 1) hr
  have h2 : Q.targetChart a t v (y 0) (y 1) = Q.chart a (t,(v,y)) := by
    rw [BufferSlab.targetChart,plane_eta]
  rw [h2] at h1
  have h3 := Q.arc_phase ht H (Metric.closedBall_subset_closedBall
    (show 3*R ≤ radiusTwo 2 Λ R by linarith [Q.radii_order.2.1,Q.radii_order.2.2.1]) hy) hs.1
  rw [Q.charts.u_chart a ht] at h3
  have h4 : BufferSlab.phaseConst 2 Λ I₀ (3*R) * s ≤ BufferSlab.phaseConst 2 Λ I₀ (3*R) * h :=
    mul_le_mul_of_nonneg_left hs.2 (zero_le_one.trans Q.constants_pos.1)
  have h5 := abs_sub_le (Q.u (t,Q.targetChart a t (v+r) (y 0) (Z t v (y 0) (y 1) r),H.arc s))
    (Q.u (t,Q.chart a (t,(v,y)),H.arc s)) v
  rw [shiftWidth,add_mul]
  linarith

/-- The estimate at a fixed time. -/
theorem shift_slice {t : ℝ} (ht : t ∈ Icc 0 S) {g : Space → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y in {y : R₂ | Q.chart a (t,(v,y)) ∈ closedBall (0:Space) (3*R)}, ∫⁻ r in Icc 0 (h^2),
      g (Q.targetChart a t (v+r) (y 0) (Z t v (y 0) (y 1) r)) ≤
    2048 * ∫⁻ w in closedBall v (shiftWidth Λ I₀ R * h), ∫⁻ x, g x
      ∂sectionArea Q.phase t w (H.arc s) := by
  have hc := ((Q.charts.chart_smooth a).spatial ht).continuous
  have hu := (Q.charts.phase_smooth ht (H.arc s)).continuous
  obtain ⟨W,hW⟩ : ∃ W : Set Space, W = {x | |Q.u (t,x,H.arc s) - v| ≤ shiftWidth Λ I₀ R * h} :=
    ⟨_,rfl⟩
  have hWm : MeasurableSet W := hW ▸
    (isClosed_le (hu.sub continuous_const).abs continuous_const).measurableSet
  obtain ⟨g',hg'⟩ : ∃ g', g' = W.indicator g := ⟨_,rfl⟩
  have hgm : Measurable g' := hg' ▸ hg.indicator hWm
  have h1 : ∫⁻ y in {y : R₂ | Q.chart a (t,(v,y)) ∈ closedBall (0:Space) (3*R)},
      ∫⁻ r in Icc 0 (h^2), g (Q.targetChart a t (v+r) (y 0) (Z t v (y 0) (y 1) r)) ≤
      ∫⁻ y : R₂, ∫⁻ r in Icc 0 (h^2),
        g' (Q.targetChart a t (v+r) (y 0) (Z t v (y 0) (y 1) r)) := by
    refine (setLIntegral_mono' (Metric.isClosed_closedBall.preimage
      (hc.comp (continuous_const.prodMk continuous_id))).measurableSet fun y hy =>
        setLIntegral_mono' measurableSet_Icc fun r hr => ?_).trans (setLIntegral_le_lintegral _ _)
    rw [hg',indicator_of_mem (hW ▸ Q.shift_level H hh D hs v ht hy hr)]
  have hZc : Continuous fun q : ℝ × ℝ × ℝ × ℝ => Z t q.1 q.2.1 q.2.2.1 q.2.2.2 :=
    (D.contDiff ht).continuous
  have hp : Continuous fun q : R₂ × ℝ => (v,q.1 0,q.1 1,q.2) :=
    continuous_const.prodMk (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      continuous_fst).prodMk (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        continuous_fst).prodMk continuous_snd))
  have h2 : Measurable fun q : R₂ × ℝ =>
      g' (Q.targetChart a t (v+q.2) (q.1 0) (Z t v (q.1 0) (q.1 1) q.2)) := by
    have h3 : (fun q : R₂ × ℝ => Q.targetChart a t (v+q.2) (q.1 0) (Z t v (q.1 0) (q.1 1) q.2)) =
        fun q => Q.chart a (t,splitLabel ((v+q.2,q.1 0),Z t v (q.1 0) (q.1 1) q.2)) :=
      funext fun q => by
        rw [splitLabel_apply]
        rfl
    have h4 : Continuous fun q : R₂ × ℝ =>
        Q.chart a (t,splitLabel ((v+q.2,q.1 0),Z t v (q.1 0) (q.1 1) q.2)) :=
      hc.comp (splitLabel.continuous.comp (((continuous_const.add continuous_snd).prodMk
        (continuous_fst.comp (continuous_snd.comp hp))).prodMk (hZc.comp hp)))
    exact hgm.comp (h3 ▸ h4).measurable
  obtain ⟨J,hJ⟩ : ∃ J : ℝ → ℝ≥0∞, J = fun p => ∫⁻ y : R₂, g' (Q.chart a (t,(p,y))) := ⟨_,rfl⟩
  have h3 (r : ℝ) : ∫⁻ y : R₂, g' (Q.targetChart a t (v+r) (y 0) (Z t v (y 0) (y 1) r)) ≤
      128 * J (v+r) := by
    have h4 := lintegral_shear (ζ := fun y z => Z t v y z r)
      (ζ' := fun y z => deriv (fun z => Z t v y z r) z) (m := 1/128)
      (g := fun w => g' (Q.chart a (t,(v+r,w)))) (by norm_num)
      (hZc.comp (f := fun q : ℝ × ℝ => (v,q.1,q.2,r)) (by fun_prop)).measurable
      (fun y z => D.slope_deriv ht v y z r) (fun y z => (D.slope t ht v y z r).1)
      (hgm.comp (hc.comp (continuous_const.prodMk continuous_id)).measurable)
    rw [hJ]
    refine h4.trans_eq ?_
    norm_num
  have h4 : ∫⁻ y : R₂, ∫⁻ r in Icc 0 (h^2),
      g' (Q.targetChart a t (v+r) (y 0) (Z t v (y 0) (y 1) r)) ≤ 128 * ∫⁻ p, J p := by
    rw [lintegral_lintegral_swap h2.aemeasurable]
    refine (lintegral_mono h3).trans ((setLIntegral_le_lintegral _ _).trans_eq ?_)
    rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_left_eq_self J v]
  have h5 : ∫⁻ p, J p ≤ 8 * ∫⁻ x, g' x ∂PhaseSlab.sliceVolume Q.slab t := by
    rw [Q.charts.lintegral_slice a ht hgm,← lintegral_const_mul' _ _ (by norm_num),hJ]
    refine (lintegral_prod (fun z : ℝ × R₂ => g' (Q.chart a (t,z)))
      (hgm.comp hc.measurable).aemeasurable).symm.trans_le (lintegral_mono fun z => ?_)
    have h6 := (Q.charts.volumeDensity_bounds a ht z).2.1
    have h7 : (1:ℝ≥0∞) ≤ 8 * ENNReal.ofReal (Q.volumeDensity a (t,z)) := by
      rw [show (8:ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num at h6 ⊢; linarith)
    calc g' (Q.chart a (t,z)) = 1 * g' (Q.chart a (t,z)) := (one_mul _).symm
      _ ≤ _ := (mul_le_mul_left h7 _).trans_eq (mul_assoc _ _ _)
  have h6 : ∫⁻ x, g' x ∂PhaseSlab.sliceVolume Q.slab t ≤
      ∫⁻ w in closedBall v (shiftWidth Λ I₀ R * h), 2 * ∫⁻ x, g x
        ∂sectionArea Q.phase t w (H.arc s) := by
    rw [PhaseSlab.coarea_slice Q.phase ht (mem_univ (H.arc s)) hgm,
      ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
    refine lintegral_mono fun w => ?_
    by_cases hw : w ∈ closedBall v (shiftWidth Λ I₀ R * h)
    · rw [indicator_of_mem hw,← lintegral_const_mul' _ _ (by norm_num)]
      refine lintegral_mono fun x => ?_
      rw [mul_comm]
      refine mul_le_mul' ?_ (hg' ▸ indicator_le_self W g x)
      refine (ENNReal.ofReal_le_ofReal (Q.charts.b_mem t ht x (H.arc s)).2).trans_eq ?_
      norm_num
    · rw [indicator_of_notMem hw]
      refine (lintegral_congr_ae ?_).trans_le (lintegral_zero (μ := sectionArea Q.phase t w
        (H.arc s))).le
      have h7 : ∀ᵐ x ∂sectionArea Q.phase t w (H.arc s), x ∈ PhaseSlab.cut Q.phase t w (H.arc s) :=
        PhaseSlab.sectionArea_compl Q.phase t w (H.arc s)
      filter_upwards [h7] with x hx
      have h8 : Q.u (t,x,H.arc s) = w := hx
      rw [hg',indicator_of_notMem,zero_mul]
      rw [hW,mem_setOf_eq,h8]
      exact fun h9 => hw (by rwa [Metric.mem_closedBall,Real.dist_eq])
  rw [lintegral_const_mul' _ _ (by norm_num)] at h6
  refine h1.trans (h4.trans ((mul_le_mul_right (h5.trans (mul_le_mul_right h6 _)) _).trans_eq ?_))
  rw [← mul_assoc,← mul_assoc]
  norm_num

/-- The estimate for the integral in the time, in the target chart. -/
theorem shift_time {G : ℝ × Space → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ t in Icc 0 S, ∫⁻ y in {y : R₂ | Q.chart a (t,(v,y)) ∈ closedBall (0:Space) (3*R)},
      ∫⁻ r in Icc 0 (h^2), G (t,Q.targetChart a t (v+r) (y 0) (Z t v (y 0) (y 1) r)) ≤
    ENNReal.ofReal (4096 * shiftWidth Λ I₀ R * h) *
      ⨆ w, ∫⁻ p, G p ∂face Q.phase w (H.arc s) := by
  have hc0 : 0 ≤ shiftWidth Λ I₀ R := by
    rw [shiftWidth]
    linarith [Q.constants_pos.1]
  have hJ : Measurable fun q : ℝ × ℝ => ∫⁻ x, G (q.1,x) ∂sectionArea Q.phase q.1 q.2 (H.arc s) :=
    (PhaseSlab.measurable_section_integral Q.phase (Z := Unit) (f := fun z => G z.2)
      (hG.comp measurable_snd)).comp (f := fun q : ℝ × ℝ => ((),q.1,q.2,H.arc s)) (by fun_prop)
  refine (setLIntegral_mono' measurableSet_Icc fun t ht =>
    Q.shift_slice H hh D hs v ht (hG.comp measurable_prodMk_left)).trans ?_
  rw [lintegral_const_mul' _ _ (by norm_num),lintegral_lintegral_swap hJ.aemeasurable]
  have h1 : ∫⁻ w in closedBall v (shiftWidth Λ I₀ R * h), ∫⁻ t in Icc 0 S,
      ∫⁻ x, G (t,x) ∂sectionArea Q.phase t w (H.arc s) ≤
      ∫⁻ _ in closedBall v (shiftWidth Λ I₀ R * h),
        ⨆ w, ∫⁻ p, G p ∂face Q.phase w (H.arc s) := by
    refine lintegral_mono fun w => ?_
    exact (PhaseSlab.lintegral_face Q.phase hG w (H.arc s)).symm.trans_le
      (le_iSup (fun w => ∫⁻ p, G p ∂face Q.phase w (H.arc s)) w)
  refine (mul_le_mul_right h1 _).trans_eq ?_
  rw [setLIntegral_const,Real.volume_closedBall,mul_comm (⨆ w, _),← mul_assoc]
  congr 1
  rw [show (2048:ℝ≥0∞) = ENNReal.ofReal 2048 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

end BufferInput

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ) {θ : Sphere} (a : AngularBasis θ)
    (Z : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (v : ℝ)

/-- The point `x_h(r)` of the path which starts at a point of the level v of `u_ω`. -/
def shiftPoint (p : ℝ × Space) (r : ℝ) : Space :=
  B.targetChart a p.1 (v+r) (B.planar a p 0) (Z p.1 v (B.planar a p 0) (B.planar a p 1) r)

variable {B a Z v}

theorem shiftPoint_chart (hB : B.Charts 2) {t : ℝ} (ht : t ∈ Icc 0 S) (y z r : ℝ) :
    B.shiftPoint a Z v (t,B.targetChart a t v y z) r =
      B.targetChart a t (v+r) y (Z t v y z r) := by
  have h1 : B.planar a (t,B.targetChart a t v y z) = !₂[y,z] := hB.planar_chart ht a (v,!₂[y,z])
  rw [shiftPoint,h1]
  rfl

/-- The planar labels are continuous on the slab. -/
theorem planar_continuousOn (hB : B.Charts 2) :
    ContinuousOn (B.planar a) (Icc 0 S ×ˢ (univ : Set Space)) := by
  have h1 : B.planar a = (fun w => ((label a).symm w).2) ∘ fun p : ℝ × Space => Ψ B.u p.1 θ p.2 :=
    funext fun p => (congrArg Prod.snd (B.labels_eq a p)).symm
  rw [h1]
  exact (continuous_snd.comp (label a).symm.continuous).comp_continuousOn
    (hB.slices θ).smooth.smooth.continuousOn

end BufferSlab

/-- The constant `C_R` of `st:sector:shift`. -/
def shiftConst (Λ I₀ R : ℝ) : ℝ := 16384 * shiftWidth Λ I₀ R

namespace BufferInput

variable {S Λ I₀ C η R : ℝ} (Q : BufferInput S Λ 2 I₀ C η R) {θ ν : Sphere} (H : ShortPair θ ν)
    {a : AngularBasis θ} {h : ℝ} (hh : 0 < h) {Z : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (D : Displacement Q.toBufferSlab a (H.arc h) h Z) {s : ℝ} (hs : s ∈ Icc 0 h) (v : ℝ)
include hh D hs

/-- The integral estimate of `st:sector:shift` on the face `{u_ω = v}`. -/
theorem shift_face {F : ℝ × Space → ℝ≥0∞}
    (hF : Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict F)) :
    ∫⁻ p in Icc 0 S ×ˢ closedBall (0:Space) (3*R),
        (∫⁻ r in Icc 0 (h^2), F (p.1,Q.shiftPoint a Z v p r)) ∂face Q.phase v θ ≤
      ENNReal.ofReal (shiftConst Λ I₀ R * h) * ⨆ w, ∫⁻ p, F p ∂face Q.phase w (H.arc s) := by
  obtain ⟨M,hM⟩ : ∃ M : Set (ℝ × Space), M = Icc 0 S ×ˢ univ := ⟨_,rfl⟩
  have hMm : MeasurableSet M := hM ▸ measurableSet_Icc.prod .univ
  have hKm : MeasurableSet (Icc (0:ℝ) S ×ˢ closedBall (0:Space) (3*R)) :=
    measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet
  rw [← hM] at hF
  obtain ⟨G,hG⟩ : ∃ G, G = M.indicator F := ⟨_,rfl⟩
  have hGm : Measurable G := hG ▸ BufferSlab.indicator_measurable hMm hM.subset (hM ▸ hF)
  have hGF (p : ℝ × Space) (hp : p.1 ∈ Icc 0 S) : G p = F p := by
    rw [hG,indicator_of_mem (hM ▸ ⟨hp,mem_univ _⟩)]
  have h1 (w : ℝ) : ∫⁻ p, F p ∂face Q.phase w (H.arc s) = ∫⁻ p, G p ∂face Q.phase w (H.arc s) := by
    refine lintegral_congr_ae ?_
    filter_upwards [BufferSlab.face_mem (B := Q.toBufferSlab) w (H.arc s)] with p hp
    exact (hGF p hp.1).symm
  obtain ⟨g,hg⟩ : ∃ g : ℝ × Space → ℝ≥0∞,
    g = fun p => ∫⁻ r in Icc 0 (h^2), F (p.1,Q.shiftPoint a Z v p r) := ⟨_,rfl⟩
  have h2 : Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict g) := by
    have hp := continuousOn_iff_continuous_restrict.mp
      (BufferSlab.planar_continuousOn (B := Q.toBufferSlab) (a := a) Q.charts)
    have h3 : Continuous fun q : (Icc (0:ℝ) S ×ˢ (univ : Set Space) : Set _) × ℝ =>
        (q.1.val.1,Q.shiftPoint a Z v q.1.val q.2) := by
      have h4 : (fun q : (Icc (0:ℝ) S ×ˢ (univ : Set Space) : Set _) × ℝ =>
          Q.shiftPoint a Z v q.1.val q.2) = fun q => Q.chart a (q.1.val.1,splitLabel
            ((v+q.2,Q.planar a q.1.val 0),
              Z q.1.val.1 v (Q.planar a q.1.val 0) (Q.planar a q.1.val 1) q.2)) :=
        funext fun q => by
          rw [splitLabel_apply]
          rfl
      have h5 (i : Fin 2) : Continuous fun q : (Icc (0:ℝ) S ×ˢ (univ : Set Space) : Set _) × ℝ =>
          Q.planar a q.1.val i :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hp.comp continuous_fst)
      have h6 : Continuous fun q : (Icc (0:ℝ) S ×ˢ (univ : Set Space) : Set _) × ℝ => q.1.val.1 :=
        continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
      refine h6.prodMk (h4 ▸ ?_)
      refine (Q.charts.chart_smooth a).smooth.continuousOn.comp_continuous (h6.prodMk
        (splitLabel.continuous.comp (((continuous_const.add continuous_snd).prodMk (h5 0)).prodMk
          (D.smooth.smooth.continuousOn.comp_continuous (h6.prodMk (continuous_const.prodMk
            ((h5 0).prodMk ((h5 1).prodMk continuous_snd)))) fun q => ⟨q.1.2.1,mem_univ _⟩))))
        fun q => ⟨q.1.2.1,mem_univ _⟩
    have h4 : Measurable fun p : (Icc (0:ℝ) S ×ˢ (univ : Set Space) : Set _) =>
        ∫⁻ r in Icc 0 (h^2), G (p.val.1,Q.shiftPoint a Z v p.val r) :=
      (hGm.comp h3.measurable).lintegral_prod_right'
    have h5 : (Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict g = fun p =>
        ∫⁻ r in Icc 0 (h^2), G (p.val.1,Q.shiftPoint a Z v p.val r) := funext fun p => by
      change g p.val = _
      rw [hg]
      exact lintegral_congr fun r => (hGF (p.val.1,Q.shiftPoint a Z v p.val r) p.2.1).symm
    rw [h5]
    exact h4
  have h3 (t : ℝ) (ht : t ∈ Icc 0 S) : ∫⁻ y, ENNReal.ofReal (Q.areaDensity a (t,(v,y))) *
      (Icc (0:ℝ) S ×ˢ closedBall (0:Space) (3*R)).indicator g (t,Q.chart a (t,(v,y))) ≤
      4 * ∫⁻ y in {y : R₂ | Q.chart a (t,(v,y)) ∈ closedBall (0:Space) (3*R)},
        ∫⁻ r in Icc 0 (h^2), G (t,Q.targetChart a t (v+r) (y 0) (Z t v (y 0) (y 1) r)) := by
    have hE : MeasurableSet {y : R₂ | Q.chart a (t,(v,y)) ∈ closedBall (0:Space) (3*R)} :=
      (Metric.isClosed_closedBall.preimage (((Q.charts.chart_smooth a).spatial ht).continuous.comp
        (continuous_const.prodMk continuous_id))).measurableSet
    rw [← lintegral_const_mul' _ _ (by norm_num),← lintegral_indicator hE]
    refine lintegral_mono fun y => ?_
    by_cases hy : Q.chart a (t,(v,y)) ∈ closedBall (0:Space) (3*R)
    · rw [indicator_of_mem (show (t,Q.chart a (t,(v,y))) ∈
          Icc (0:ℝ) S ×ˢ closedBall (0:Space) (3*R) from ⟨ht,hy⟩),
        indicator_of_mem (mem_setOf_eq ▸ hy)]
      refine mul_le_mul' ?_ (le_of_eq ?_)
      · refine (ENNReal.ofReal_le_ofReal (Q.charts.areaDensity_bounds a ht (v,y)).2.2).trans_eq ?_
        norm_num
      · rw [hg]
        refine lintegral_congr fun r => ?_
        have h4 : Q.chart a (t,(v,y)) = Q.targetChart a t v (y 0) (y 1) := by
          rw [BufferSlab.targetChart,plane_eta]
        change F (t,Q.shiftPoint a Z v (t,Q.chart a (t,(v,y))) r) = _
        rw [h4,BufferSlab.shiftPoint_chart Q.charts ht]
        exact (hGF (t,Q.targetChart a t (v+r) (y 0) (Z t v (y 0) (y 1) r)) ht).symm
    · rw [indicator_of_notMem fun h4 => hy h4.2,mul_zero]
      exact zero_le
  have h4 : ∫⁻ p in Icc 0 S ×ˢ closedBall (0:Space) (3*R), g p ∂face Q.phase v θ ≤
      4 * (ENNReal.ofReal (4096 * shiftWidth Λ I₀ R * h) *
        ⨆ w, ∫⁻ p, G p ∂face Q.phase w (H.arc s)) := by
    rw [← lintegral_indicator hKm,Q.charts.lintegral_face a v (BufferSlab.indicator_measurable hKm
      (prod_mono subset_rfl (subset_univ _)) h2)]
    refine (setLIntegral_mono' measurableSet_Icc h3).trans ?_
    rw [lintegral_const_mul' _ _ (by norm_num)]
    exact mul_le_mul_right (Q.shift_time H hh D hs v hGm) _
  rw [hg] at h4
  refine h4.trans_eq ?_
  simp only [h1]
  rw [← mul_assoc,show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul (by norm_num),
    shiftConst]
  congr 2
  ring

end BufferInput
section Cap

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A} {P : Preparation p₀} {S h₀ η I₀ δ : ℝ} {ν θ : Sphere}

/-- **Lemma `st:sector:shift`.** The constant depends only on the preparation and on `I₀`. The path
`x_h` starting at a point p of the level v of `u_ω` is `r ↦ D.shiftPoint a Z v p r`, and Z is the
displacement of the second label with its derivative bounds. -/
theorem PreparedBuffer.shift (D : PreparedBuffer P S h₀ η I₀) (T : TargetCap P I₀ δ ν θ)
    {a : AngularBasis θ} (ha : TargetBasis ν a) {h : ℝ} (hh : h ∈ Ioc 0 (roundAngle θ ν)) :
    ∃ Z, Displacement D.toBufferSlab a (targetArc θ ν h) h Z ∧ ∀ v,
      (∀ t ∈ Icc 0 S, ∀ y z r, D.shiftPoint a Z v (t,D.targetChart a t v y z) r =
        D.targetChart a t (v+r) y (Z t v y z r)) ∧
      ∀ s ∈ Icc 0 h, ∀ F : ℝ × Space → ℝ≥0∞,
        Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict F) →
        ∫⁻ p in Icc 0 S ×ˢ closedBall (0:Space) (3*P.R),
            (∫⁻ r in Icc 0 (h^2), F (p.1,D.shiftPoint a Z v p r)) ∂face D.phase v θ ≤
          ENNReal.ofReal (shiftConst P.par.Λ I₀ P.R * h) *
            ⨆ w, ∫⁻ p, F p ∂face D.phase w (targetArc θ ν s) := by
  obtain ⟨-,h1,-,-,h2,-⟩ := D.cap_arc T
  have h3 : θ ≠ ν := fun h4 => absurd (hh.1.trans_le hh.2) (by simp [h2 h4])
  have H := h1 h3
  rw [targetArc_eq H]
  obtain ⟨Z,hZ⟩ := D.input.exists_displacement H (T.mem.trans T.le) ((targetBasis_iff H a).mp ha) hh
  exact ⟨Z,hZ,fun v => ⟨fun t ht y z r => BufferSlab.shiftPoint_chart D.input.charts ht y z r,
    fun s hs F hF => D.input.shift_face H hh.1 hZ hs v hF⟩⟩

end Cap
end Curvature.Optical.Buffer
