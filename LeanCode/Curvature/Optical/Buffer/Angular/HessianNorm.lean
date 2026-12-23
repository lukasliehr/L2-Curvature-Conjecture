import Curvature.Optical.Buffer.Angular.AngularSmooth
import Curvature.Optical.Buffer.Angular.HessianLabels
import Curvature.Optical.Buffer.Angular.ShearDerivatives
import Curvature.Optical.Buffer.Angular.StartSection

/-!
# The angular second derivative of the normal on compact sections

Step 2 of `st:fd115-1:normal-derivatives`, estimates in `L²`. On `D_t = {y : |x(t,y)| ≤ r₂}` the
rays start in the ball of the cap test. The bound along the rays, the comparison of `dA_t` with `dy`
and `‖F‖_{2,1} ≤ 2‖F‖₂` give `‖1_{K₂}C_ab‖_{L²(P_t)} ≤ C_Rη` for the entries of `C = Π∇^σW`, and
`|d_ωJ| ≤ |C|+|H_G|` gives the estimate for `d_ωJ`.
-/

open Filter MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Manifold NNReal Topology
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open NormalizedPhase (AngularBasis label)
open PhaseSlab (length₂ normalC normalE planeBasis)
open Sharp (X time)

/-- A continuous function on the slab is continuous on every slice. -/
theorem slice_continuousOn {S t : ℝ} {F : Type*} [TopologicalSpace F] {f : ℝ × Space → F}
    (hf : ContinuousOn f (Icc 0 S ×ˢ (univ : Set Space))) (ht : t ∈ Icc 0 S) :
    Continuous fun x => f (t,x) :=
  hf.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨ht,mem_univ x⟩

namespace Face

section Compare

variable (f : Face) {S Λ : ℝ} {B : BufferSlab S Λ} (h : B.Charts 2) {t : ℝ} (ht : t ∈ Icc 0 S)
    {g : Space → ℝ≥0∞} (hg : Measurable g)
include h ht hg

/-- `dA_t ≤ 4 dy` in the optical chart. -/
theorem area_le_label : eLpNorm g 2 (f.area B t) ≤
    2 * eLpNorm (fun y => g (f.point B (t,y))) 2 volume := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
  rw [lintegral_sq,mul_pow,lintegral_sq,f.lintegral_area h ht (hg.pow_const 2),
    ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun y => mul_le_mul' ?_ le_rfl
  refine (ENNReal.ofReal_le_ofReal (f.density_two h ht y).2).trans_eq ?_
  rw [ENNReal.ofReal_ofNat]
  norm_num

/-- `dy ≤ 4 dA_t` in the optical chart. -/
theorem label_le_area : eLpNorm (fun y => g (f.point B (t,y))) 2 volume ≤
    2 * eLpNorm g 2 (f.area B t) := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
  rw [lintegral_sq,mul_pow,lintegral_sq,f.lintegral_area h ht (hg.pow_const 2),
    ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun y => ?_
  rw [← mul_assoc]
  refine le_mul_of_one_le_left' ?_
  have h₁ : (2:ℝ≥0∞) ^ 2 = ENNReal.ofReal 4 := by
    rw [ENNReal.ofReal_ofNat]
    norm_num
  rw [h₁,← ENNReal.ofReal_mul (by norm_num),ENNReal.one_le_ofReal]
  linarith [(f.density_two h ht y).1]

end Compare

/-- The norm of a constant on the part of a section in a ball. -/
theorem ball_norm_le (f : Face) {S Λ : ℝ} {B : BufferSlab S Λ} (h : B.Charts 2) {t r : ℝ}
    (ht : t ∈ Icc 0 S) (hr : 0 ≤ r) (c : ℝ≥0∞) :
    eLpNorm ((closedBall (0:Space) r).indicator fun _ => c) 2 (f.area B t) ≤
      c * ENNReal.ofReal (8*√Λ*r) := by
  rw [eLpNorm_indicator_const isClosed_closedBall.measurableSet two_ne_zero ENNReal.ofNat_ne_top,
    enorm_eq_self]
  refine mul_le_mul_right ?_ c
  have h₁ : closedBall (0:Space) r = {x | ‖x‖ ≤ r} := by
    ext x
    simp
  have hΛ := B.Λ_pos.le
  rw [h₁]
  refine (ENNReal.rpow_le_rpow (f.area_two h ht hr) (by positivity)).trans_eq ?_
  have h₂ : 64*Λ*r^2 = (8*√Λ*r)^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hΛ]
    norm_num
  have h₃ : 0 ≤ 8*√Λ*r := by positivity
  rw [h₂,ENNReal.ofReal_pow h₃,← ENNReal.rpow_two,← ENNReal.rpow_mul]
  norm_num

end Face

namespace SignedFace

variable {K Λ : ℝ} (F : SignedFace K Λ)

theorem rate_continuous {a c : planeAt F.face.θ} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) :
    ContinuousOn (F.rateLength a c) (Icc 0 F.S ×ˢ (univ : Set Space)) := by
  have hg {f : ℝ × Space → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc 0 F.S ×ˢ (univ : Set Space))) :
      ContinuousOn (fun q => F.B.slab.length q (F.B.slab.grad q f)) (Icc 0 F.S ×ˢ univ) :=
    (F.B.pair_smooth (F.B.grad_contDiff hf) (F.B.grad_contDiff hf)).continuousOn.sqrt
  have hl : ContDiffOn ℝ ∞ F.B.phase.logn (Icc 0 F.S ×ˢ (univ : Set Space)) :=
    F.B.lapse_smooth.smooth.log fun q hq =>
      (lt_of_lt_of_le (by norm_num) (F.B.lapse q.1 hq.1 q.2).1).ne'
  exact ((continuousOn_const.mul (hg hl)).add (continuousOn_const.mul
    (hg (lapse_contDiff F.B.phase F.face.θ)))).add (continuousOn_const.mul
      ((F.slopeA_continuous a ha).add (F.slopeA_continuous c hc)))

/-- The estimate of one entry of C on the part of a section in the ball of radius r, if the rays
which end there start in the ball of radius r₀. -/
theorem screen_section {a c : planeAt F.face.θ} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) {κ r r₀ : ℝ}
    (hκ : ∀ s ∈ Icc 0 F.S, ∀ x, ‖F.B.db (s,x) F.face.θ‖ ≤ κ) (hr : 0 ≤ r)
    (hr₀ : ∀ s ∈ Icc 0 F.S, r + √Λ*s < r₀) {C₀ C₁ : ℝ≥0∞}
    (h₀ : eLpNorm (fun x => ENNReal.ofReal (F.screenEntry a c (0,x))) 2
      ((F.face.area F.B 0).restrict (ball 0 r₀)) ≤ C₀)
    (h₁ : F.face.norm₂ F.B (fun q => ENNReal.ofReal (F.rateLength a c q)) ≤ C₁) {t : ℝ}
    (ht : t ∈ Icc 0 F.S) :
    eLpNorm ((closedBall (0:Space) r).indicator fun x =>
      ENNReal.ofReal (F.screenEntry a c (t,x))) 2 (F.face.area F.B t) ≤
        64 * (C₀ + ENNReal.ofReal (136*κ) * ENNReal.ofReal (8*√Λ*r) + C₁) := by
  have h0 : (0:ℝ) ∈ Icc 0 F.S := left_mem_Icc.mpr F.B.pos.le
  have hc₀ (s : ℝ) (hs : s ∈ Icc 0 F.S) :
      Measurable fun x => ENNReal.ofReal (F.screenEntry a c (s,x)) :=
    (ENNReal.continuous_ofReal.comp (slice_continuousOn (F.B.screen_continuous a c) hs)).measurable
  have hp (s : ℝ) (hs : s ∈ Icc 0 F.S) : Measurable fun y => F.face.point F.B (s,y) :=
    ((F.face.point_contDiffOn F.charts).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) fun y => ⟨hs,mem_univ y⟩).measurable
  let g : Space → ℝ≥0∞ := (closedBall (0:Space) r).indicator fun x =>
    ENNReal.ofReal (F.screenEntry a c (t,x))
  let g₀ : Space → ℝ≥0∞ := (ball (0:Space) r₀).indicator fun x =>
    ENNReal.ofReal (F.screenEntry a c (0,x))
  let g₁ : Space → ℝ≥0∞ := (closedBall (0:Space) r).indicator fun _ => ENNReal.ofReal (136*κ)
  let R : ℝ × Space → ℝ≥0∞ := fun q => ENNReal.ofReal (F.rateLength a c q)
  let I : X → ℝ≥0∞ := fun y => ∫⁻ s, R (F.face.chart F.B (s,y)) ∂time F.S
  have hg : Measurable g := (hc₀ t ht).indicator isClosed_closedBall.measurableSet
  have hg₀ : Measurable g₀ := (hc₀ 0 h0).indicator isOpen_ball.measurableSet
  have hg₁ : Measurable g₁ := measurable_const.indicator isClosed_closedBall.measurableSet
  have hR := F.face_continuous (ENNReal.continuous_ofReal.comp_continuousOn
    (F.rate_continuous ha hc))
  have hI : Measurable I := by
    obtain ⟨G,hG,he⟩ := F.face.exists_pullback F.charts hR.1
    have h₂ : I = fun y => ∫⁻ s, G (s,y) ∂time F.S := funext fun y =>
      setLIntegral_congr_fun measurableSet_Icc fun s hs => (he s hs y).symm
    rw [h₂]
    exact hG.lintegral_prod_left'
  have key (y : X) : g (F.face.point F.B (t,y)) ≤ ((16:ℝ≥0) : ℝ≥0∞) *
      ∑ i : Fin 3, (![fun y => g₀ (F.face.point F.B (0,y)),fun y => g₁ (F.face.point F.B (t,y)),I]
        : Fin 3 → X → ℝ≥0∞) i y := by
    rw [Fin.sum_univ_three]
    change _ ≤ _ * (g₀ (F.face.point F.B (0,y)) + g₁ (F.face.point F.B (t,y)) + I y)
    by_cases hy : F.face.point F.B (t,y) ∈ closedBall (0:Space) r
    · have hy₀ : F.face.point F.B (0,y) ∈ ball (0:Space) r₀ := by
        have h₂ := F.charts.X_sub F.face.θ ht (label F.face.a (F.face.v,y))
        have h₃ := norm_sub_norm_le (F.face.point F.B (0,y)) (F.face.point F.B (t,y))
        rw [norm_sub_rev] at h₃
        rw [mem_closedBall_zero_iff] at hy
        rw [mem_ball_zero_iff]
        exact lt_of_le_of_lt (by linarith [h₃.trans h₂]) (hr₀ t ht)
      have k₁ : g (F.face.point F.B (t,y)) =
          ENNReal.ofReal (F.screenEntry a c (F.face.chart F.B (t,y))) := indicator_of_mem hy _
      have k₂ : g₀ (F.face.point F.B (0,y)) =
          ENNReal.ofReal (F.screenEntry a c (F.face.chart F.B (0,y))) := indicator_of_mem hy₀ _
      have k₃ : g₁ (F.face.point F.B (t,y)) = ENNReal.ofReal (136*κ) := indicator_of_mem hy _
      rw [k₁,k₂,k₃]
      have k₄ : ENNReal.ofReal (128 * ‖F.B.db (F.face.chart F.B (0,y)) F.face.θ‖ +
          8 * ‖F.B.db (F.face.chart F.B (t,y)) F.face.θ‖) ≤ ENNReal.ofReal (136*κ) :=
        ENNReal.ofReal_le_ofReal (by
          have e₁ := hκ 0 h0 (F.face.point F.B (0,y))
          have e₂ := hκ t ht (F.face.point F.B (t,y))
          change 128 * ‖F.B.db (0,F.face.point F.B (0,y)) F.face.θ‖ +
            8 * ‖F.B.db (t,F.face.point F.B (t,y)) F.face.θ‖ ≤ _
          linarith)
      refine (F.screenEntry_transport ha hc ht y).trans ?_
      change _ + _ + 8 * I y ≤ _
      have e₁ : ((16:ℝ≥0) : ℝ≥0∞) = 16 := rfl
      rw [e₁,mul_add,mul_add]
      refine add_le_add (add_le_add le_rfl (k₄.trans ?_)) (mul_le_mul_left ?_ _)
      · exact le_mul_of_one_le_left' (by norm_num)
      · norm_num
    · rw [show g (F.face.point F.B (t,y)) = 0 from indicator_of_notMem hy _]
      exact zero_le
  have n₀ : eLpNorm (fun y => g₀ (F.face.point F.B (0,y))) 2 volume ≤ 2 * C₀ := by
    refine (F.face.label_le_area F.charts h0 hg₀).trans (mul_le_mul_right ?_ _)
    exact (eLpNorm_indicator_eq_eLpNorm_restrict isOpen_ball.measurableSet).trans_le h₀
  have n₁ : eLpNorm (fun y => g₁ (F.face.point F.B (t,y))) 2 volume ≤
      2 * (ENNReal.ofReal (136*κ) * ENNReal.ofReal (8*√Λ*r)) :=
    (F.face.label_le_area F.charts ht hg₁).trans
      (mul_le_mul_right (F.face.ball_norm_le F.charts ht hr _) _)
  have n₂ : eLpNorm I 2 volume ≤ 2 * C₁ := by
    refine (power_two volume I).symm.trans_le ?_
    have h₂ := F.face.norm₂₁_le F.charts hR.1
    rw [ENNReal.ofReal_ofNat] at h₂
    exact h₂.trans (mul_le_mul_right h₁ _)
  have hs := power_sum_le (m := (volume : Measure X)) (q := 2) one_le_two Finset.univ 16
    (F := ![fun y => g₀ (F.face.point F.B (0,y)),fun y => g₁ (F.face.point F.B (t,y)),I])
    (fun i _ => by
      fin_cases i
      · exact (hg₀.comp (hp 0 h0)).aemeasurable
      · exact (hg₁.comp (hp t ht)).aemeasurable
      · exact hI.aemeasurable) (.of_forall key)
  rw [Fin.sum_univ_three] at hs
  refine (F.face.area_le_label F.charts ht hg).trans ((mul_le_mul_right (hs.trans
    (mul_le_mul_right (add_le_add (add_le_add n₀ n₁) n₂) _)) _).trans_eq ?_)
  have e₁ : ((16:ℝ≥0) : ℝ≥0∞) = 16 := rfl
  rw [e₁]
  ring

end SignedFace
end Curvature.Optical.Buffer
