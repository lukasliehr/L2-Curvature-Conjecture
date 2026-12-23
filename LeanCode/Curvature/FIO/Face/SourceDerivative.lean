import Curvature.FIO.Face.SourceNorms

/-!
# One face bound for two transport operators

Lemma `st:p1-source:derivative`. For `f = χ₀τ(b-1)^r`, `e = ηκ^r` and `G_ϖ = Lf + ϖ d f` with
`ϖ ∈ {0,1}` there is one nonnegative Borel function `B_f` of the point and the angle with
`(1+|χ|)|d_Pf| ≤ B_f` and `|d_PG_ϖ| ≤ (1+|χ|)B_f`. On every face at an admissible angle `B_f` and
`G_ϖ` in `L²`, `G_ϖ` in `L³` and `∇G_ϖ` in `L^{3/2}` are at most a multiple of `e`. The constant
depends only on the choices of the prefix, on `K_f` and on `K₀`.
-/

open Filter MeasureTheory Metric Polynomial Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.FIO.Face

open Aggregation
open Angular (Space Sphere)
open AngularCutoff (Weights.lapse Weights.powers Weights.volume)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (BufferSlab function_contDiff ordinaryLength ordinaryLength_nonneg)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ}
    {X : SignedPrefix C S η} {Kf Raff : ℝ} (h : X.FaceInput Kf Raff)

include h in
/-- The source `G_ϖ` is continuous on the closed slab. -/
theorem prefixSource_continuous (r : ℕ) (ϖ : ℝ) (θ : Sphere) :
    ContinuousOn (fun q => prefixSource X r ϖ q θ) (Icc 0 S ×ˢ univ) := by
  rw [prefix_source h r ϖ θ]
  exact (function_contDiff
    (shiftedRate_smooth (B := prefixSlab h) C.smooth (Weights.lapse r) ϖ)).continuousOn

/-- The function `1_𝓑` of the ball `|x| ≤ 2R`. -/
def ballOne (C : PrefixChoices p) (q : ℝ × Space) : ℝ :=
  {q : ℝ × Space | ‖q.2‖ ≤ 2 * C.R}.indicator (fun _ => (1:ℝ)) q

theorem ballOne_mem (C : PrefixChoices p) (q : ℝ × Space) : ballOne C q ∈ Icc (0:ℝ) 1 := by
  rw [ballOne]
  by_cases hq : q ∈ {q : ℝ × Space | ‖q.2‖ ≤ 2 * C.R}
  · rw [indicator_of_mem hq]
    exact ⟨zero_le_one,le_rfl⟩
  · rw [indicator_of_notMem hq]
    exact ⟨le_rfl,zero_le_one⟩

/-- The two fixed constants of the cutoff coefficients and of the lapse powers. -/
structure SourceConstants (h : X.FaceInput Kf Raff) (c₀ Cw : ℝ) : Prop where
  pos : 0 < c₀
  pos' : 0 < Cw
  cutoff : ∀ (θ : Sphere) (q : ℝ × Space), q.1 ∈ Icc 0 S →
    |cutoff₀ C.χ₀ q| + X.datum.slab.length q (X.datum.slab.grad q (cutoff₀ C.χ₀)) ≤
        c₀ * (Icc 0 S ×ˢ closedBall (0:Space) (2 * C.R)).indicator 1 q ∧
      |cutoff₁ (prefixSlab h) θ C.χ₀ q| +
          X.datum.slab.length q (X.datum.slab.grad q (cutoff₁ (prefixSlab h) θ C.χ₀)) ≤
        c₀ * (Icc 0 S ×ˢ closedBall (0:Space) (2 * C.R)).indicator 1 q
  powers : ∀ (r : ℕ) (s : ℝ), |s - 1| ≤ (1 / 64 : ℝ) / 2 →
    |(Weights.lapse r).eval s| + |(derivative (Weights.lapse r)).eval s| +
      |(Weights.volume r).eval s| + |(derivative (Weights.volume r)).eval s| ≤ Cw * (1 / 64) ^ r

section Angle
variable {K₀ c₀ Cw : ℝ} {θ : Sphere} (hθ : AngleBounds X K₀ θ) (hK₀ : 1 ≤ K₀)
    (H : SourceConstants h c₀ Cw) (r : ℕ) {ϖ : ℝ} (hϖ : |ϖ| ≤ 1)
include hθ hK₀ H hϖ

/-- The pointwise bounds for the polynomials `A_r` and `V_r - ϖA_r`. -/
theorem prefix_point {q : ℝ × Space} (hq : q.1 ∈ Icc 0 S) :
    PointBounds (prefixSlab h) θ C.χ₀ q (Weights.lapse r) (shiftPoly (Weights.lapse r) ϖ)
      (Cw * (1 / 64) ^ r) K₀ (c₀ * ballOne C q) := by
  have hp := H.powers r ((prefixSlab h).phase.b q θ) (X.near q hq θ)
  have hi : (Icc 0 S ×ˢ closedBall (0:Space) (2 * C.R)).indicator 1 q = ballOne C q := by
    rw [ballOne]
    by_cases hx : ‖q.2‖ ≤ 2 * C.R
    · have hm : q ∈ Icc 0 S ×ˢ closedBall (0:Space) (2 * C.R) :=
        ⟨hq,mem_closedBall_zero_iff.mpr hx⟩
      rw [indicator_of_mem (show q ∈ {q : ℝ × Space | ‖q.2‖ ≤ 2 * C.R} from hx),
        indicator_of_mem hm]
      rfl
    · have hm : q ∉ Icc 0 S ×ˢ closedBall (0:Space) (2 * C.R) :=
        fun hm => hx (mem_closedBall_zero_iff.mp hm.2)
      rw [indicator_of_notMem (show q ∉ {q : ℝ × Space | ‖q.2‖ ≤ 2 * C.R} from hx),
        indicator_of_notMem hm]
  obtain ⟨h₀,h₁⟩ := H.cutoff θ q hq
  rw [hi] at h₀ h₁
  set s := (prefixSlab h).phase.b q θ with hs
  have a₁ := abs_nonneg ((Weights.lapse r).eval s)
  have a₂ := abs_nonneg ((derivative (Weights.lapse r)).eval s)
  have a₃ := abs_nonneg ((Weights.volume r).eval s)
  have a₄ := abs_nonneg ((derivative (Weights.volume r)).eval s)
  have e : shiftPoly (Weights.lapse r) ϖ =
      Weights.volume r - Polynomial.C ϖ * Weights.lapse r := rfl
  have hw (a : ℝ) : |ϖ * a| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg a) hϖ
  have hη₁ : K₀ * η ≤ K₀ := by
    refine mul_le_of_le_one_right (zero_le_one.trans hK₀) (X.size.2.trans (by norm_num))
  exact {
    slab := hq
    one_le := hK₀
    value := by linarith
    slope := by linarith
    value' := by
      rw [e,eval_sub,eval_mul,eval_C]
      refine (abs_sub _ _).trans ?_
      linarith [hw ((Weights.lapse r).eval s)]
    slope' := by
      rw [e,derivative_sub,derivative_C_mul,eval_sub,eval_mul,eval_C]
      refine (abs_sub _ _).trans ?_
      linarith [hw ((derivative (Weights.lapse r)).eval s)]
    trace := (hθ.trace q hq).trans hη₁
    cut₀ := h₀
    cut₁ := h₁ }

omit hθ hK₀ hϖ in
/-- The factor of the cutoff can be dropped. -/
theorem prefix_factor (q : ℝ × Space) :
    0 ≤ c₀ * ballOne C q * (Cw * (1 / 64) ^ r) ∧
      c₀ * ballOne C q * (Cw * (1 / 64) ^ r) ≤ c₀ * (Cw * (1 / 64) ^ r) := by
  have h₁ := ballOne_mem C q
  have h₂ := H.pos
  have h₃ : 0 ≤ Cw * (1 / 64) ^ r := mul_nonneg H.pos'.le (by positivity)
  refine ⟨mul_nonneg (mul_nonneg h₂.le h₁.1) h₃,mul_le_mul_of_nonneg_right ?_ h₃⟩
  exact mul_le_of_le_one_right h₂.le h₁.2

/-- The two pointwise inequalities. -/
theorem prefix_pointwise {q : ℝ × Space} (hq : q.1 ∈ Icc 0 S) :
    (1 + ordinaryLength X.phase θ .chi q) *
        X.phase.size q θ (one (X.phase.gradP θ (fun q => X.f r q θ) q)) ≤
      3 * K₀ * (c₀ * (Cw * (1 / 64) ^ r)) * majorant (prefixSlab h) θ q ∧
    X.phase.size q θ (one (X.phase.gradP θ (fun q => prefixSource X r ϖ q θ) q)) ≤
      (1 + ordinaryLength X.phase θ .chi q) *
        (3 * K₀ * (c₀ * (Cw * (1 / 64) ^ r)) * majorant (prefixSlab h) θ q) := by
  have hb := prefix_point h hθ hK₀ H r hϖ hq
  obtain ⟨f₀,f₁⟩ := prefix_factor h H r q
  have hP := majorant_nonneg (prefixSlab h) θ q
  have hx : 0 ≤ ordinaryLength X.phase θ .chi q := ordinaryLength_nonneg X.phase θ .chi q
  rw [prefix_symbol h r θ,prefix_source h r ϖ θ]
  constructor
  · refine (hb.screen_density C.smooth).trans (mul_le_mul_of_nonneg_right ?_ hP)
    exact mul_le_mul_of_nonneg_left f₁ (by positivity)
  · refine (hb.screen_rate C.smooth).trans ?_
    have h₁ : 2 * K₀ * (c₀ * ballOne C q * (Cw * (1 / 64) ^ r)) ≤
        3 * K₀ * (c₀ * (Cw * (1 / 64) ^ r)) := by
      refine mul_le_mul (by linarith) f₁ f₀ (by positivity)
    calc _ ≤ 3 * K₀ * (c₀ * (Cw * (1 / 64) ^ r)) *
          ((1 + ordinaryLength X.phase θ .chi q) * majorant (prefixSlab h) θ q) :=
        mul_le_mul_of_nonneg_right h₁ (mul_nonneg (by positivity) hP)
      _ = _ := by ring

variable (v : ℝ)

/-- The source in `L^s`, `s = 2,3`. -/
theorem prefix_source_bound {s t : ℝ≥0∞} [ENNReal.HolderTriple t t s] (hs₁ : 1 ≤ s)
    (hs : s ∈ ({2,3,4,6} : Set ℝ≥0∞)) (ht : t ∈ ({2,4,6} : Set ℝ≥0∞)) :
    NormBound (X.faceMeasure v θ) s (fun q => prefixSource X r ϖ q θ)
      (c₀ * Cw * (3 * K₀ ^ 2 + 2 * K₀) * X.e r) := by
  have hη := X.size.1
  have hη₁ : η ≤ 1 := X.size.2.trans (by norm_num)
  have hc₀ := H.pos
  have hCw := H.pos'
  have ht' : t ∈ ({2,3,4,6} : Set ℝ≥0∞) := by
    rcases ht with rfl | rfl | rfl <;> simp
  have hm := prefix_measurable h (prefixSource_continuous h r ϖ θ) v θ
  have h₁ := prefix_chi h hθ v ht
  have h₂ := prefix_d h hθ v ht
  have h₃ := ((((h₁.mul (s := s) h₁).add (h₂.mul (s := s) (prefix_tau hθ v h ht')) hs₁).add
    (prefix_tau hθ v h hs) hs₁).scale (a := c₀ * (Cw * (1 / 64) ^ r)) (by positivity))
  refine (h₃.dom hm ((prefix_ae v θ).mono fun q hq => ?_)).weaken ?_
  · have hb := prefix_point h hθ hK₀ H r hϖ hq
    obtain ⟨f₀,f₁⟩ := prefix_factor h H r q
    have hx := ordinaryLength_nonneg X.phase θ .chi q
    have hy := ordinaryLength_nonneg X.phase θ .d q
    have e := congrFun (prefix_source h r ϖ θ) q
    change |prefixSource X r ϖ q θ| ≤ _
    rw [e]
    refine (hb.abs_rate C.smooth).trans ?_
    refine (mul_le_mul_of_nonneg_right f₁ (add_nonneg (add_nonneg (sq_nonneg _)
      (mul_nonneg hy (abs_nonneg _))) (abs_nonneg _))).trans (le_of_eq ?_)
    rw [sq]
    rfl
  · have e₁ : η * η ≤ η := by nlinarith
    have e₂ : K₀ * η * (K₀ * η) + K₀ * η * (2 * (K₀ * η)) + 2 * (K₀ * η) ≤
        (3 * K₀ ^ 2 + 2 * K₀) * η := by nlinarith [sq_nonneg K₀]
    calc _ ≤ c₀ * (Cw * (1 / 64) ^ r) * ((3 * K₀ ^ 2 + 2 * K₀) * η) :=
          mul_le_mul_of_nonneg_left e₂ (by positivity)
      _ = _ := by
        rw [SignedPrefix.e]
        ring

omit hϖ in
/-- The majorant function in `L²`. -/
theorem prefix_joint : NormBound (X.faceMeasure v θ) 2
    (fun q => 3 * K₀ * (c₀ * (Cw * (1 / 64) ^ r)) * majorant (prefixSlab h) θ q)
      (3 * K₀ * (c₀ * Cw) * majorantConstant h.one_le K₀ * X.e r) := by
  have hc₀ := H.pos
  have hCw := H.pos'
  refine ((prefix_majorant h hθ v).scale (a := 3 * K₀ * (c₀ * (Cw * (1 / 64) ^ r)))
    (by positivity)).weaken (le_of_eq ?_)
  rw [SignedPrefix.e]
  ring

/-- The full gradient of the source in `L^{3/2}`. -/
theorem prefix_gradient_bound : NormBound (X.faceMeasure v θ) (3/2)
    (X.opticalSlab.gradLength fun q => prefixSource X r ϖ q θ)
      ((3 * K₀ * (c₀ * Cw) * majorantConstant h.one_le K₀ * (ballArea C Kf + K₀) +
        c₀ * Cw * (K₀ * firstConstant h.one_le K₀)) * X.e r) := by
  haveI := holder_mixed
  have hη := X.size.1
  have hη₁ : η ≤ 1 := X.size.2.trans (by norm_num)
  have hc₀ := H.pos
  have hCw := H.pos'
  have hq₁ : (1:ℝ≥0∞) ≤ 3/2 := by
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    norm_num
  have hs := shiftedRate_smooth (B := prefixSlab h) (θ := θ) C.smooth (Weights.lapse r) ϖ
  have hm : AEStronglyMeasurable (X.opticalSlab.gradLength fun q => prefixSource X r ϖ q θ)
      (X.faceMeasure v θ) := by
    rw [prefix_source h r ϖ θ]
    exact prefix_measurable h ((prefixSlab h).gradLength_continuous (function_contDiff hs)) v θ
  have hβ := prefix_joint h hθ hK₀ H r v
  have hz : NormBound (X.faceMeasure v θ) 2 (ordinaryLength X.phase θ .gradtau)
      (firstConstant h.one_le K₀ * η) := (prefix_shear h hθ v).2.weaken
    (mul_le_mul_of_nonneg_right (firstConstant_ge h.one_le (zero_le_one.trans hK₀)).2.1 hη.le)
  have h₁ := (((prefix_ball h v θ).mul (s := 3/2) hβ).add
    ((prefix_chi h hθ v (s := 6) (by simp)).mul (s := 3/2) hβ) hq₁).add
      (((prefix_d h hθ v (s := 6) (by simp)).mul (s := 3/2) hz).scale
        (a := c₀ * (Cw * (1 / 64) ^ r)) (by positivity)) hq₁
  refine (h₁.dom hm ((prefix_ae v θ).mono fun q hq => ?_)).weaken ?_
  · have hb := prefix_point h hθ hK₀ H r hϖ hq
    obtain ⟨f₀,f₁⟩ := prefix_factor h H r q
    obtain ⟨i₀,i₁⟩ := ballOne_mem C q
    have hx : 0 ≤ ordinaryLength X.phase θ .chi q := ordinaryLength_nonneg X.phase θ .chi q
    have hy : 0 ≤ ordinaryLength X.phase θ .d q := ordinaryLength_nonneg X.phase θ .d q
    have hz : 0 ≤ ordinaryLength X.phase θ .gradtau q :=
      ordinaryLength_nonneg X.phase θ .gradtau q
    have hP := majorant_nonneg (prefixSlab h) θ q
    rw [abs_of_nonneg (show 0 ≤ X.opticalSlab.gradLength (fun q => prefixSource X r ϖ q θ) q from
      Real.sqrt_nonneg _),prefix_source h r ϖ θ]
    refine (hb.gradient_rate C.smooth).trans (add_le_add ?_
      (mul_le_mul_of_nonneg_right f₁ (mul_nonneg hy hz)))
    change _ ≤ ballOne C q * (3 * K₀ * (c₀ * (Cw * (1 / 64) ^ r)) * majorant (prefixSlab h) θ q) +
      ordinaryLength X.phase θ .chi q *
        (3 * K₀ * (c₀ * (Cw * (1 / 64) ^ r)) * majorant (prefixSlab h) θ q)
    set P := majorant (prefixSlab h) θ q
    set x := ordinaryLength X.phase θ .chi q
    have hw₀ : 0 ≤ c₀ * (Cw * (1 / 64) ^ r) := by positivity
    have g₁ : 0 ≤ K₀ * (c₀ * (Cw * (1 / 64) ^ r)) * P := by positivity
    have g₂ : ballOne C q * x ≤ x := mul_le_of_le_one_left hx i₁
    have g₃ := mul_nonneg g₁ i₀
    have g₄ := mul_nonneg g₁ hx
    have g₅ := mul_le_mul_of_nonneg_left g₂ g₁
    change 2 * K₀ * (c₀ * ballOne C q * (Cw * (1 / 64) ^ r)) * ((1 + x) * P) ≤ _
    nlinarith
  · have e₁ : 0 ≤ majorantConstant h.one_le K₀ * η := (prefix_majorant h hθ v).nonneg
    have e₂ : 0 ≤ firstConstant h.one_le K₀ * η := hz.nonneg
    have e₃ : K₀ * η ≤ K₀ := mul_le_of_le_one_right (by positivity) hη₁
    have e₄ : 0 ≤ X.e r := (X.e_pos r).le
    have e₅ := hβ.nonneg
    have k₁ : K₀ * η * (3 * K₀ * (c₀ * Cw) * majorantConstant h.one_le K₀ * X.e r) ≤
        K₀ * (3 * K₀ * (c₀ * Cw) * majorantConstant h.one_le K₀ * X.e r) :=
      mul_le_mul_of_nonneg_right e₃ e₅
    have k₂ : c₀ * (Cw * (1 / 64) ^ r) * (K₀ * η * (firstConstant h.one_le K₀ * η)) ≤
        c₀ * (Cw * (1 / 64) ^ r) * (K₀ * (firstConstant h.one_le K₀ * η)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e₃ e₂) (by positivity)
    refine (add_le_add (add_le_add le_rfl k₁) k₂).trans (le_of_eq ?_)
    rw [SignedPrefix.e]
    ring

end Angle

/-! ### The common function -/

/-- The function `B_f = a P` on the closed slab times the sphere, extended by zero. -/
def sourceMajorant (h : X.FaceInput Kf Raff) (a : ℝ) (z : (ℝ × Space) × Sphere) : ℝ :=
  a * ((Icc (0:ℝ) S ×ˢ (univ : Set Space)) ×ˢ (univ : Set Sphere)).indicator
    (fun z => majorant (prefixSlab h) z.2 z.1) z

theorem sourceMajorant_measurable (a : ℝ) : Measurable (sourceMajorant h a) := by
  classical
  refine measurable_const.mul ?_
  rw [← Set.piecewise_eq_indicator]
  exact (continuous_majorant (prefixSlab h)).measurable_piecewise continuousOn_const
    ((measurableSet_Icc.prod MeasurableSet.univ).prod MeasurableSet.univ)

theorem sourceMajorant_nonneg {a : ℝ} (ha : 0 ≤ a) (z : (ℝ × Space) × Sphere) :
    0 ≤ sourceMajorant h a z :=
  mul_nonneg ha (indicator_nonneg (fun z _ => majorant_nonneg (prefixSlab h) z.2 z.1) z)

theorem sourceMajorant_eq (a : ℝ) {q : ℝ × Space} (hq : q.1 ∈ Icc 0 S) (θ : Sphere) :
    sourceMajorant h a (q,θ) = a * majorant (prefixSlab h) θ q := by
  have hm : (q,θ) ∈ (Icc (0:ℝ) S ×ˢ (univ : Set Space)) ×ˢ (univ : Set Sphere) :=
    ⟨⟨hq,mem_univ _⟩,mem_univ _⟩
  rw [sourceMajorant,indicator_of_mem hm]

private theorem sum_four {a b c d : ℝ≥0∞} {α β γ δ e : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (h₁ : a ≤ ENNReal.ofReal α) (h₂ : b ≤ ENNReal.ofReal β)
    (h₃ : c ≤ ENNReal.ofReal γ) (h₄ : d ≤ ENNReal.ofReal δ) (h : α + β + γ + δ ≤ e) :
    a + b + c + d ≤ ENNReal.ofReal e := by
  refine (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans ?_
  rw [← ENNReal.ofReal_add hα hβ,← ENNReal.ofReal_add (add_nonneg hα hβ) hγ,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hα hβ) hγ) hδ]
  exact ENNReal.ofReal_le_ofReal h

/-- **Lemma** `st:p1-source:derivative`. The constant is chosen after the choices of the prefix,
`K_f` and `K₀`. It serves every height, size, prefix, affine radius, Borel set of angles, power and
level. The function `B_f` is Borel on all points and angles and is the same for `ϖ = 0,1`. The
gradients are full slice gradients. The lengths `thetaLength`, `turnLength` and `.acc` are
`|χ+k_P|`, `|∇_NN|` and `|∇log n|`. -/
theorem source_derivative (C : PrefixChoices p) {Kf K₀ : ℝ} (hKf : 1 ≤ Kf) (hK₀ : 1 ≤ K₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S η : ℝ} {X : SignedPrefix C S η} {Raff : ℝ} (_ : X.FaceInput Kf Raff)
      {O : Set Sphere} (_ : MeasurableSet O) (_ : ∀ θ ∈ O, AngleBounds X K₀ θ),
      (∀ r : ℕ, ∃ Bf : (ℝ × Space) × Sphere → ℝ, Measurable Bf ∧ (∀ z, 0 ≤ Bf z) ∧
        (∀ q : ℝ × Space, q.1 ∈ Icc 0 S → ∀ θ ∈ O,
          (1 + ordinaryLength X.phase θ .chi q) *
              X.phase.size q θ (one (X.phase.gradP θ (fun q => X.f r q θ) q)) ≤ Bf (q,θ) ∧
          ∀ ϖ ∈ ({0,1} : Set ℝ),
            X.phase.size q θ (one (X.phase.gradP θ (fun q => prefixSource X r ϖ q θ) q)) ≤
              (1 + ordinaryLength X.phase θ .chi q) * Bf (q,θ)) ∧
        ∀ θ ∈ O, ∀ v : ℝ, ∀ ϖ ∈ ({0,1} : Set ℝ),
          eLpNorm (fun q => Bf (q,θ)) 2 (X.faceMeasure v θ) +
            eLpNorm (fun q => prefixSource X r ϖ q θ) 2 (X.faceMeasure v θ) +
            eLpNorm (fun q => prefixSource X r ϖ q θ) 3 (X.faceMeasure v θ) +
            eLpNorm (X.opticalSlab.gradLength fun q => prefixSource X r ϖ q θ) (3/2)
              (X.faceMeasure v θ) ≤ ENNReal.ofReal (c * X.e r)) ∧
      ∀ θ ∈ O, ∀ v : ℝ,
        eLpNorm (X.opticalSlab.gradLength fun q => (X.phase.jet q θ).d) 2 (X.faceMeasure v θ) +
            eLpNorm (X.opticalSlab.gradLength fun q => X.tau q θ) 2 (X.faceMeasure v θ) ≤
          ENNReal.ofReal (c * η) ∧
        ∀ s ∈ ({2,4,6} : Set ℝ≥0∞),
          eLpNorm (thetaLength X.phase θ) s (X.faceMeasure v θ) +
            eLpNorm (turnLength X.phase θ) s (X.faceMeasure v θ) +
            eLpNorm (ordinaryLength X.phase θ .acc) s (X.faceMeasure v θ) +
            eLpNorm (ordinaryLength X.phase θ .d) s (X.faceMeasure v θ) ≤
          ENNReal.ofReal (c * η) := by
  obtain ⟨c₀,hc₀,hcut⟩ := prefix_cutoff (p := p) hKf
  obtain ⟨Cw,hCw,hw⟩ := Weights.powers
  have hk₀ : 0 ≤ K₀ := zero_le_one.trans hK₀
  have hkf : 0 ≤ Kf := zero_le_one.trans hKf
  obtain ⟨g₁,g₂,g₃⟩ := firstConstant_ge hKf hk₀
  have hF : 0 ≤ firstConstant hKf K₀ := hk₀.trans g₁
  have hM : 0 ≤ majorantConstant hKf K₀ := by
    rw [majorantConstant]
    positivity
  have hB : 0 ≤ ballArea C Kf := by
    have := Real.pi_pos
    rw [ballArea]
    positivity
  set c₁ := 3 * K₀ * (c₀ * Cw) * majorantConstant hKf K₀ with e₁
  set c₂ := c₀ * Cw * (3 * K₀ ^ 2 + 2 * K₀) with e₂
  set c₃ := c₁ * (ballArea C Kf + K₀) + c₀ * Cw * (K₀ * firstConstant hKf K₀) with e₃
  have h₁ : 0 ≤ c₁ := by positivity
  have h₂ : 0 ≤ c₂ := by positivity
  have h₃ : 0 ≤ c₃ := by positivity
  refine ⟨c₁ + 2 * c₂ + c₃ + 2 * firstConstant hKf K₀ + 4 * K₀ + 2 * Kf,by positivity,?_⟩
  intro S η X Raff h O _ hO
  have hη := X.size.1
  have H : SourceConstants h c₀ Cw := ⟨hc₀,hCw,fun θ q hq => hcut C h θ q hq,hw⟩
  have hϖ {ϖ : ℝ} (hϖ : ϖ ∈ ({0,1} : Set ℝ)) : |ϖ| ≤ 1 := by
    rcases hϖ with rfl | rfl <;> simp
  refine ⟨fun r => ?_,fun θ hθ v => ⟨?_,fun s hs => ?_⟩⟩
  · have ha : 0 ≤ 3 * K₀ * (c₀ * (Cw * (1 / 64) ^ r)) := by positivity
    refine ⟨sourceMajorant h (3 * K₀ * (c₀ * (Cw * (1 / 64) ^ r))),
      sourceMajorant_measurable h _,sourceMajorant_nonneg h ha,fun q hq θ hθ => ?_,
        fun θ hθ v ϖ hw => ?_⟩
    · rw [sourceMajorant_eq h _ hq θ]
      exact ⟨(prefix_pointwise h (hO θ hθ) hK₀ H r (ϖ := 0) (by simp) hq).1,fun ϖ hw =>
        (prefix_pointwise h (hO θ hθ) hK₀ H r (hϖ hw) hq).2⟩
    · haveI := holder_six
      haveI := holder_four
      have a₁ := prefix_joint h (hO θ hθ) hK₀ H r v
      have a₂ := prefix_source_bound h (hO θ hθ) hK₀ H r (hϖ hw) v (s := 2) (t := 4)
        (by norm_num) (by simp) (by simp)
      have a₃ := prefix_source_bound h (hO θ hθ) hK₀ H r (hϖ hw) v (s := 3) (t := 6)
        (by norm_num) (by simp) (by simp)
      have a₄ := prefix_gradient_bound h (hO θ hθ) hK₀ H r (hϖ hw) v
      have a₅ : eLpNorm (fun q => sourceMajorant h (3 * K₀ * (c₀ * (Cw * (1 / 64) ^ r))) (q,θ)) 2
          (X.faceMeasure v θ) ≤ ENNReal.ofReal (c₁ * X.e r) :=
        (eLpNorm_congr_ae ((prefix_ae v θ).mono fun q hq =>
          sourceMajorant_eq h _ hq θ)).trans_le a₁.le
      have he := (X.e_pos r).le
      refine sum_four (mul_nonneg h₁ he) (mul_nonneg h₂ he) (mul_nonneg h₂ he)
        (mul_nonneg h₃ he) a₅ a₂.le a₃.le a₄.le ?_
      nlinarith [mul_nonneg hF he,mul_nonneg hk₀ he,mul_nonneg hkf he]
  · have a₁ := (prefix_nonaffinity h (hO θ hθ) v).weaken (mul_le_mul_of_nonneg_right g₃ hη.le)
    have a₂ := (prefix_shear h (hO θ hθ) v).2.weaken (mul_le_mul_of_nonneg_right g₂ hη.le)
    refine (add_le_add a₁.le a₂.le).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hF hη.le) (mul_nonneg hF hη.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_nonneg h₁ hη.le,mul_nonneg h₂ hη.le,mul_nonneg h₃ hη.le,
      mul_nonneg hk₀ hη.le,mul_nonneg hkf hη.le]
  · have hθ' := hO θ hθ
    have a₁ := prefix_theta h hθ' v hs
    have a₂ := hθ'.turn v s hs
    have a₃ : eLpNorm (ordinaryLength X.phase θ .acc) s (X.faceMeasure v θ) ≤
        ENNReal.ofReal (2 * (Kf * η)) := by
      rcases hs with rfl | rfl | rfl
      · exact (prefix_acc h v θ (n := 2) le_rfl).le
      · exact (prefix_acc h v θ (n := 4) (by norm_num)).le
      · exact (prefix_acc h v θ (n := 6) (by norm_num)).le
    have a₄ := hθ'.d v s hs
    refine sum_four (by positivity) (by positivity) (by positivity) (by positivity) a₁ a₂ a₃ a₄ ?_
    nlinarith [mul_nonneg h₁ hη.le,mul_nonneg h₂ hη.le,mul_nonneg h₃ hη.le,mul_nonneg hF hη.le,
      mul_nonneg hk₀ hη.le,mul_nonneg hkf hη.le]

end Curvature.FIO.Face
