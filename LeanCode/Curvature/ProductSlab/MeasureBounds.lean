import Curvature.ProductSlab.Cut
import Curvature.ProductSlab.SliceNorms
import Curvature.ProductSlab.Volume

/-!
# Slice and volume norms on a cut

Lemma `st:fd156-1:measure-bounds`. With `1/2 ≤ n ≤ 1` the volume `n dt dμ_t` is comparable with
`dt dμ_t`, and the interval has length at most one. The slice norms of the coefficients are
bounded at every time and not only almost everywhere, because the suprema over all times are the
essential suprema for continuous lengths.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

/-- The square of the second seminorm is the integral of the squared length. -/
theorem enorm_square {X V : Type*} [MeasurableSpace X] [ENorm V] {μ : Measure X} (f : X → V) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,← ENNReal.rpow_two,
    ← ENNReal.rpow_mul]
  norm_num

variable {S : ℝ}

theorem Window.length_le_one (W : Window S) (hS : S ≤ 1) : W.dt univ ≤ 1 := by
  rw [W.dt_univ]
  have h₁ := (W.sub (left_mem_Icc.mpr W.lt.le)).1
  have h₂ := (W.sub (right_mem_Icc.mpr W.lt.le)).2
  exact ENNReal.ofReal_le_one.mpr (by linarith)

namespace Framed

variable (D : Framed S) (W : Window S) {V : Type*} {b lam K : ℝ}

/-- The slice integrals of a Borel function are Borel in time. -/
theorem slice_measurable {F : W.J × Space → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun r => ∫⁻ x, F (r,x) ∂D.μ (D.time W r) := by
  have hJ : Measurable fun q : W.J × Space => ENNReal.ofReal (D.density W q) :=
    (D.density_continuous W).measurable.ennreal_ofReal
  have he (r : W.J) : ∫⁻ x, F (r,x) ∂D.μ (D.time W r) =
      ∫⁻ x, ENNReal.ofReal (D.density W (r,x)) * F (r,x) := by
    have h₁ : Measurable fun x => ENNReal.ofReal (D.density W (r,x)) :=
      hJ.comp measurable_prodMk_left
    have h₂ : Measurable fun x => F (r,x) := hF.comp measurable_prodMk_left
    rw [D.μ_eq W r,lintegral_withDensity_eq_lintegral_mul _ h₁ h₂]
    rfl
  rw [funext he]
  exact (hJ.mul hF).lintegral_prod_right'

section Borel

variable [ENorm V] {U : W.J × Space → V} (hU : Measurable fun q => ‖U q‖ₑ)
include hU

/-- The slice norms with finite exponent are Borel in time. -/
theorem norm_measurable {p : ℝ≥0∞} (hp : p ≠ ⊤) : Measurable (D.norm W p U) := by
  rcases eq_or_ne p 0 with rfl | h₀
  · rw [show D.norm W 0 U = fun _ => 0 from funext fun r => eLpNorm_exponent_zero]
    exact measurable_const
  · rw [show D.norm W p U = fun r => (∫⁻ x, ‖U (r,x)‖ₑ ^ p.toReal ∂D.μ (D.time W r)) ^
      (1 / p.toReal) from funext fun r => eLpNorm_eq_lintegral_rpow_enorm_toReal h₀ hp]
    exact (D.slice_measurable W (hU.pow_const _)).pow_const _

omit hU in
theorem mixed_square (U : W.J × Space → V) : D.mixed W 2 2 U ^ 2 =
    ∫⁻ r, ∫⁻ x, ‖U (r,x)‖ₑ ^ 2 ∂D.μ (D.time W r) ∂W.dt := by
  rw [mixed,timeNorm,enorm_square]
  exact lintegral_congr fun r => enorm_square _

theorem total_square : D.total W 2 U ^ 2 =
    ∫⁻ r, ∫⁻ x, ‖U (r,x)‖ₑ ^ 2 * ENNReal.ofReal (D.n W (r,x)) ∂D.μ (D.time W r) ∂W.dt := by
  rw [total,enorm_square]
  exact D.lintegral_vol W (hU.pow_const 2)

/-- The comparisons of the lemma for one nonnegative Borel length. -/
theorem measure_bounds (hn : ∀ q, D.n W q ∈ Icc (1/2 : ℝ) 1) :
    D.total W 2 U ≤ D.mixed W 2 2 U ∧
    D.mixed W 2 2 U ≤ ENNReal.ofReal √2 * D.total W 2 U ∧
    D.mixed W 1 2 U ≤ D.mixed W 2 2 U ∧ D.mixed W 2 2 U ≤ D.mixed W ⊤ 2 U := by
  have hm := D.norm_measurable W hU (p := 2) ENNReal.ofNat_ne_top
  have h₁ := W.length_le_one D.le_one
  refine ⟨?_,?_,?_,?_⟩
  · refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
    rw [D.total_square W hU,D.mixed_square W U]
    refine lintegral_mono fun r => lintegral_mono fun x => ?_
    exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr (hn _).2)
  · refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
    rw [mul_pow,D.total_square W hU,D.mixed_square W U,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt zero_le_two]
    have hG : Measurable fun q : W.J × Space => ‖U q‖ₑ ^ 2 * ENNReal.ofReal (D.n W q) :=
      (hU.pow_const 2).mul (D.n_continuous W).measurable.ennreal_ofReal
    refine (lintegral_mono fun r => ?_).trans_eq
      (lintegral_const_mul (ENNReal.ofReal 2) (D.slice_measurable W hG))
    refine (lintegral_mono fun x => ?_).trans_eq
      (lintegral_const_mul (ENNReal.ofReal 2) (hG.comp measurable_prodMk_left))
    change ‖U (r,x)‖ₑ ^ 2 ≤ ENNReal.ofReal 2 * (‖U (r,x)‖ₑ ^ 2 * ENNReal.ofReal (D.n W (r,x)))
    rw [mul_left_comm,← ENNReal.ofReal_mul zero_le_two]
    exact le_mul_of_one_le_right' (ENNReal.one_le_ofReal.mpr (by linarith [(hn (r,x)).1]))
  · refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2)
      hm.aestronglyMeasurable).trans (mul_le_of_le_one_right' ?_)
    exact ENNReal.rpow_le_one h₁ (by norm_num)
  · refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (le_top : (2:ℝ≥0∞) ≤ ⊤)
      hm.aestronglyMeasurable).trans (mul_le_of_le_one_right' ?_)
    exact ENNReal.rpow_le_one h₁ (by simp)

end Borel

section Slices

variable [NormedAddCommGroup V] {f : W.J × Space → V} (hf : Continuous f)
include hf

/-- For a continuous field the supremum of the slice norms is the mixed norm, and the last
exponent gives the supremum over the slice. -/
theorem slice_sup {p : ℝ≥0∞} (hp : 1 ≤ p) : Measurable (D.norm W p f) ∧
    (⨆ r, D.norm W p f r) = D.mixed W ⊤ p f ∧ ∀ r, D.norm W ⊤ f r = ⨆ x, ‖f (r,x)‖ₑ := by
  have he (p : ℝ≥0∞) : D.norm W p f = densityNorm (D.density W) p f := funext fun r => by
    rw [Framed.norm,D.μ_eq W r]
    rfl
  obtain ⟨h₁,h₂,-⟩ := density_norms W.lt (D.density_continuous W) (D.density_pos W) hf hp
  refine ⟨he p ▸ h₁,?_,fun r => ?_⟩
  · refine (iSup_congr fun r => congrFun (he p) r).trans (h₂.trans ?_)
    rw [mixed,timeNorm,eLpNorm_exponent_top,he]
    rfl
  · rw [he]
    exact densityNorm_top (D.density_continuous W) (D.density_pos W) hf r

/-- A slice norm is at most the mixed norm at the time exponent infinity. -/
theorem norm_le_mixed {p : ℝ≥0∞} (hp : 1 ≤ p) (r : W.J) : D.norm W p f r ≤ D.mixed W ⊤ p f :=
  (le_iSup (D.norm W p f) r).trans_eq (D.slice_sup W hf hp).2.1

end Slices

section Coefficients

private theorem parts {a b c : ℝ≥0∞} (h : a + b ≤ c) : a ≤ c ∧ b ≤ c :=
  ⟨le_self_add.trans h,le_add_self.trans h⟩

private theorem slice_part [NormedAddCommGroup V] {f : W.J × Space → V} (hf : Continuous f)
    {p B : ℝ≥0∞} (hp : 1 ≤ p) {F : W.J → ℝ≥0∞} (hF : ∀ r, D.norm W p f r ≤ F r)
    (hB : timeNorm W ⊤ F ≤ B) (r : W.J) : D.norm W p f r ≤ B :=
  (D.norm_le_mixed W hf hp r).trans ((eLpNorm_mono_enorm hF).trans hB)

variable {D W} (h : D.Coefficients W b)
include h

/-- Every term with exponent infinity in time is bounded by b on each slice, separately for each
exponent, and `|a| ≤ b` at every point. -/
theorem Coefficients.slices : (∀ r,
    D.norm W 2 (spatialLen (D.setting W)) r ≤ ENNReal.ofReal b ∧
    D.norm W 3 (spatialLen (D.setting W)) r ≤ ENNReal.ofReal b ∧
    D.norm W 6 (spatialLen (D.setting W)) r ≤ ENNReal.ofReal b ∧
    D.norm W 2 (spatialGradLen (D.setting W)) r ≤ ENNReal.ofReal b ∧
    D.norm W 4 (temporalLen (D.setting W)) r ≤ ENNReal.ofReal b ∧
    D.norm W 6 (temporalLen (D.setting W)) r ≤ ENNReal.ofReal b ∧
    D.norm W 2 (temporalGradLen (D.setting W)) r ≤ ENNReal.ofReal b ∧
    D.norm W 3 (lapseLen (D.setting W)) r ≤ ENNReal.ofReal b ∧
    D.norm W ⊤ (lapseLen (D.setting W)) r ≤ ENNReal.ofReal b ∧
    D.norm W 2 (gradLen (D.setting W) ((D.setting W).T (D.n W))) r ≤ ENNReal.ofReal b) ∧
    ∀ q, lapseLen (D.setting W) q ≤ b := by
  obtain ⟨h₁,t₈⟩ := parts h.bound
  obtain ⟨h₂,t₇⟩ := parts h₁
  obtain ⟨h₃,-⟩ := parts h₂
  obtain ⟨h₄,-⟩ := parts h₃
  obtain ⟨h₅,t₄⟩ := parts h₄
  obtain ⟨h₆,t₃⟩ := parts h₅
  obtain ⟨t₁,t₂⟩ := parts h₆
  have c₁ := spatialLen_continuous (D.setting W)
  have c₂ := spatialGradLen_continuous (D.setting W)
  have c₃ := temporalLen_continuous (D.setting W)
  have c₄ := temporalGradLen_continuous (D.setting W)
  have c₅ := lapseLen_continuous (D.setting W)
  have c₆ := gradLen_continuous (D.setting W) (smooth_T (D.setting W) (D.n_smooth W))
  have ha := D.slice_part W c₅ le_top (fun r => le_add_self) t₇
  refine ⟨fun r => ⟨D.slice_part W c₁ one_le_two (fun r => ?_) t₁ r,
    D.slice_part W c₁ (by norm_num) (fun r => ?_) t₁ r,
    D.slice_part W c₁ (by norm_num) (fun r => le_add_self) t₁ r,
    D.slice_part W c₂ one_le_two (fun r => le_rfl) t₂ r,
    D.slice_part W c₃ (by norm_num) (fun r => le_self_add) t₃ r,
    D.slice_part W c₃ (by norm_num) (fun r => le_add_self) t₃ r,
    D.slice_part W c₄ one_le_two (fun r => le_rfl) t₄ r,
    D.slice_part W c₅ (by norm_num) (fun r => le_self_add) t₇ r,ha r,
    D.slice_part W c₆ one_le_two (fun r => le_rfl) t₈ r⟩,fun q => ?_⟩
  · exact le_self_add.trans le_self_add
  · exact le_add_self.trans le_self_add
  · have hq := (le_iSup (fun x => ‖lapseLen (D.setting W) (q.1,x)‖ₑ) q.2).trans
      (((D.slice_sup W c₅ le_rfl).2.2 q.1).symm.trans_le (ha q.1))
    rw [Real.enorm_of_nonneg (show 0 ≤ lapseLen (D.setting W) (q.1,q.2) from Real.sqrt_nonneg _)]
      at hq
    exact (ENNReal.ofReal_le_ofReal_iff h.nonneg).mp hq

/-- The two terms with exponent two in time. -/
theorem Coefficients.times : D.mixed W 2 ⊤ (temporalLen (D.setting W)) ≤ ENNReal.ofReal b ∧
    D.mixed W 2 (42/13) (temporalTimeLen (D.setting W)) ≤ ENNReal.ofReal b := by
  obtain ⟨h₁,-⟩ := parts h.bound
  obtain ⟨h₂,-⟩ := parts h₁
  obtain ⟨h₃,t₆⟩ := parts h₂
  exact ⟨(parts h₃).2,t₆⟩

end Coefficients

end Framed
end Curvature.ProductSlab
