import Curvature.Elliptic.Flat.Inverse

/-!
# The divergence source at the exponent `3/2`

For `st:a25-leaf-inverse:hessians`. Fields of compact support with the same divergence have equal
pairings with every smooth gradient. The potential of a test field therefore moves the operator
`T₃` onto the source, and Hölder's inequality with the norming field `|Y|^{-1/2} Y` gives the bound
`‖Y‖_{3/2} ≤ ‖T₃‖ ‖B‖_{3/2}`. The margin `γ₀` covers the exponent `3`, so it also absorbs the error
of the metric at the exponent `3/2`.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Real RealInnerProductSpace
noncomputable section

namespace Curvature.LeafHessian
open Elliptic.CZ
open Elliptic.Flat
open Sobolev.Homogeneous (Test)

variable {Y B : Field} {ζ : X → ℝ}

/-- Equal divergences of compact fields can be tested with every smooth function. -/
theorem pair_local (hY : HasCompactSupport Y) (hB : HasCompactSupport B)
    (h : SameDivergence Y B) {ψ : X → ℝ} (hψ : ContDiff ℝ ∞ ψ) : pair Y ψ = pair B ψ := by
  obtain ⟨R₁,h₁⟩ := hY.isCompact.isBounded.subset_closedBall (0:X)
  obtain ⟨R₂,h₂⟩ := hB.isCompact.isBounded.subset_closedBall (0:X)
  set R := max (max R₁ R₂) 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have key {Z : Field} (hZ : tsupport Z ⊆ closedBall 0 R) :
      pair Z (fun x => Cut.χ R x * ψ x) = pair Z ψ := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport Z
    · have he : (fun x => Cut.χ R x * ψ x) =ᶠ[𝓝 x] ψ := by
        filter_upwards [Cut.inner hR (mem_closedBall_zero_iff.mp (hZ hx))] with y hy
        rw [hy,one_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      change _ * fderiv ℝ _ x _ = _ * fderiv ℝ ψ x _
      rw [he.fderiv_eq]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [← key (h₁.trans (closedBall_subset_closedBall ((le_max_left _ _).trans (le_max_left _ _)))),
    ← key (h₂.trans (closedBall_subset_closedBall ((le_max_right _ _).trans (le_max_left _ _))))]
  exact h _ ((Cut.smooth hR).mul hψ) (Cut.compact hR).mul_right

theorem inner_grad (V : X) (φ : X → ℝ) (x : X) : ⟪V,grad φ x⟫ = ∑ a, V a * D a φ x := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

section Pairing

variable (hζ : ContDiff ℝ ∞ ζ) (hk : HasCompactSupport ζ)
include hk

theorem grad_support : HasCompactSupport (grad ζ) := by
  refine (hk.fderiv ℝ).mono' ?_
  refine (Function.support_subset_iff'.mpr fun x hx => ?_).trans subset_closure
  ext i
  change fderiv ℝ ζ x _ = 0
  rw [Function.notMem_support.mp hx]
  rfl

variable (hBk : HasCompactSupport B) (h : SameDivergence (grad ζ) B)
include hζ hBk h

/-- The potential of a test field moves from the gradient to the source. -/
theorem pairing_field (U : Test X) :
    ∫ x, ⟪U x,grad ζ x⟫ = ∫ x, ⟪field U x,B x⟫ := by
  have hU := fieldPotential_smooth U.contDiff U.hasCompactSupport
  have h₁ : ∫ x, ⟪U x,grad ζ x⟫ = pair U ζ :=
    integral_congr_ae (.of_forall fun x => inner_grad _ _ x)
  have h₂ : pair (field U) ζ = pair (grad ζ) (fieldPotential U) := by
    refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun a _ => ?_)
    exact mul_comm _ _
  have h₃ : pair B (fieldPotential U) = ∫ x, ⟪field U x,B x⟫ := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [real_inner_comm]
    exact (inner_grad _ _ x).symm
  rw [h₁,← h₃,← pair_local (grad_support hk) hBk h hU,← h₂]
  exact (field_divergence U.contDiff U.hasCompactSupport ζ hζ hk).symm

variable (hB : Continuous B)
include hB

/-- The same identity for all fields of `L³`. -/
theorem pairing_source (h₃ : (1:ℝ) < 3) [Fact (1 ≤ ENNReal.ofReal 3)]
    (U : Lp X (ENNReal.ofReal 3) (volume : Measure X)) :
    ∫ x, ⟪U x,grad ζ x⟫ = ∫ x, ⟪T h₃ U x,B x⟫ := by
  have hc : IsClosed {U : Lp X (ENNReal.ofReal 3) (volume : Measure X) |
      ∫ x, ⟪U x,grad ζ x⟫ = ∫ x, ⟪T h₃ U x,B x⟫} :=
    isClosed_eq (pairing_continuous (grad_smooth hζ).continuous (grad_support hk))
      ((pairing_continuous hB hBk).comp (T h₃).continuous)
  refine testLp_dense.induction (fun V hV => ?_) hc U
  obtain ⟨V,rfl⟩ := hV
  have e₁ : ∫ x, ⟪testLp X 3 V x,grad ζ x⟫ = ∫ x, ⟪V x,grad ζ x⟫ :=
    integral_congr_ae ((testLp_ae V).mono fun x hx => by dsimp only; rw [hx])
  have e₂ : ∫ x, ⟪T h₃ (testLp X 3 V) x,B x⟫ = ∫ x, ⟪field V x,B x⟫ :=
    integral_congr_ae ((T_test h₃ V).mono fun x hx => by dsimp only; rw [hx])
  exact e₁.trans ((pairing_field hζ hk hBk h V).trans e₂.symm)

end Pairing

/-- Hölder's inequality at the exponents `3` and `3/2`. -/
theorem pairing_le {Z W : Field} (hZ : AEStronglyMeasurable Z volume)
    (hW : AEStronglyMeasurable W volume) : ENNReal.ofReal (∫ x, ⟪Z x,W x⟫) ≤
      eLpNorm Z (ENNReal.ofReal 3) volume * eLpNorm W (ENNReal.ofReal (3/2)) volume := by
  haveI : ENNReal.HolderConjugate (ENNReal.ofReal 3) (ENNReal.ofReal (3/2)) :=
    ((Real.holderConjugate_iff_eq_conjExponent (by norm_num : (1:ℝ) < 3)).mpr
      (by norm_num)).ennrealOfReal
  refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
  rw [← Real.norm_eq_abs,ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← eLpNorm_one_eq_lintegral_enorm]
  refine (eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := ENNReal.ofReal 3)
    (q := ENNReal.ofReal (3/2)) (r := 1) hZ hW (fun z w => ⟪z,w⟫) 1 ?_).trans_eq ?_
  · filter_upwards with x
    simpa using abs_real_inner_le_norm (Z x) (W x)
  · simp

/-- The norming field of the exponent `3/2`. -/
def norming (Y : Field) (x : X) : X := ‖Y x‖ ^ (-(1/2):ℝ) • Y x

theorem norming_norm (Y : Field) (x : X) : ‖norming Y x‖ = ‖Y x‖ ^ (1/2:ℝ) := by
  rw [norming,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  rcases eq_or_ne ‖Y x‖ 0 with h | h
  · rw [h,mul_zero,Real.zero_rpow (by norm_num)]
  · rw [← Real.rpow_add_one h]
    norm_num

theorem norming_inner (Y : Field) (x : X) : ⟪norming Y x,Y x⟫ = ‖Y x‖ ^ (3/2:ℝ) := by
  rw [norming,real_inner_smul_left,real_inner_self_eq_norm_sq]
  rcases eq_or_ne ‖Y x‖ 0 with h | h
  · rw [h,zero_pow two_ne_zero,mul_zero,Real.zero_rpow (by norm_num)]
  · rw [← Real.rpow_natCast,← Real.rpow_add ((norm_nonneg _).lt_of_ne' h)]
    norm_num

theorem norming_three (Y : Field) : eLpNorm (norming Y) (ENNReal.ofReal 3) volume =
    eLpNorm Y (ENNReal.ofReal (3/2)) volume ^ (1/2:ℝ) := by
  rw [← eLpNorm_norm]
  simp only [norming_norm]
  rw [eLpNorm_norm_rpow Y (by norm_num),← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem norming_integral (hY : Continuous Y) (hk : HasCompactSupport Y) :
    ENNReal.ofReal (∫ x, ⟪norming Y x,Y x⟫) =
      eLpNorm Y (ENNReal.ofReal (3/2)) volume ^ (3/2:ℝ) := by
  have h₀ : (0:ℝ) < 3/2 := by norm_num
  have hi : Integrable (fun x => ‖Y x‖ ^ (3/2:ℝ)) volume := by
    have hc : HasCompactSupport fun x => ‖Y x‖ ^ (3/2:ℝ) :=
      hk.comp_left (g := fun v : X => ‖v‖ ^ (3/2:ℝ)) (by
        simp only [norm_zero]
        exact Real.zero_rpow h₀.ne')
    exact (hY.norm.rpow_const fun _ => Or.inr h₀.le).integrable_of_hasCompactSupport hc
  simp only [norming_inner]
  rw [ofReal_integral_eq_lintegral_ofReal hi
      (.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr h₀).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal h₀.le,one_div,ENNReal.rpow_inv_rpow h₀.ne']
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h₀.le]

section Estimate

variable (hζ : ContDiff ℝ ∞ ζ) (hk : HasCompactSupport ζ) (hB : Continuous B)
    (hBk : HasCompactSupport B)
include hζ hk hB hBk

/-- The divergence source is bounded at the exponent `3/2` with the constant of the exponent `3`. -/
theorem dual_estimate (h : SameDivergence (grad ζ) B) :
    eLpNorm (grad ζ) (ENNReal.ofReal (3/2)) volume ≤
      ENNReal.ofReal (cost 3) * eLpNorm B (ENNReal.ofReal (3/2)) volume := by
  have h₃ : (1:ℝ) < 3 := by norm_num
  haveI : Fact (1 ≤ ENNReal.ofReal 3) := ⟨ENNReal.one_le_ofReal.mpr h₃.le⟩
  have hY := (grad_smooth hζ).continuous
  have hYk := grad_support hk
  set a := eLpNorm (grad ζ) (ENNReal.ofReal (3/2)) volume with ha
  have ht : a ≠ ⊤ := (hY.memLp_of_hasCompactSupport hYk).2.ne
  have hU : MemLp (norming (grad ζ)) (ENNReal.ofReal 3) volume :=
    ⟨((hY.measurable.norm.pow_const _).smul hY.measurable).aestronglyMeasurable,by
      rw [norming_three]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ht⟩
  have h₁ : a ^ (3/2:ℝ) ≤ ENNReal.ofReal (cost 3) * a ^ (1/2:ℝ) *
      eLpNorm B (ENNReal.ofReal (3/2)) volume := by
    have e₁ : ∫ x, ⟪norming (grad ζ) x,grad ζ x⟫ = ∫ x, ⟪hU.toLp _ x,grad ζ x⟫ :=
      integral_congr_ae (hU.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
    rw [ha,← norming_integral hY hYk,e₁,pairing_source hζ hk hBk h hB h₃]
    refine (pairing_le (Lp.aestronglyMeasurable _) hB.aestronglyMeasurable).trans
      (mul_le_mul_left ?_ _)
    rw [← norming_three,← Lp.enorm_toLp hU,← Lp.enorm_def,← ofReal_norm,← ofReal_norm,
      ← ENNReal.ofReal_mul (cost_nonneg 3)]
    refine ENNReal.ofReal_le_ofReal (((T h₃).le_opNorm _).trans_eq ?_)
    rw [cost_eq h₃]
  rcases eq_or_ne a 0 with hz | hz
  · rw [hz]
    exact zero_le
  have h₄ : a ^ (3/2:ℝ) = a * a ^ (1/2:ℝ) := by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num,ENNReal.rpow_add_of_nonneg _ _ zero_le_one
      (by norm_num),ENNReal.rpow_one]
  rw [h₄,mul_right_comm] at h₁
  exact (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hz) ht).ne'
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ht).ne).mp h₁

/-- The margin absorbs the error of the coefficients at the exponent `3/2`. -/
theorem perturbed_estimate {E : X → X →L[ℝ] X} (hE : Continuous E)
    (he : ∀ᵐ x ∂(volume : Measure X), ‖E x‖ ≤ margin)
    (h : SameDivergence (fun x => grad ζ x + E x (grad ζ x)) B) :
    eLpNorm (grad ζ) (ENNReal.ofReal (3/2)) volume ≤
      ENNReal.ofReal (2 * cost 3) * eLpNorm B (ENNReal.ofReal (3/2)) volume := by
  have hY := (grad_smooth hζ).continuous
  have hYk := grad_support hk
  have hEY : Continuous fun x => E x (grad ζ x) := hE.clm_apply hY
  have hEk : HasCompactSupport fun x => E x (grad ζ x) :=
    hYk.mono fun x hx hz => hx (by dsimp only; rw [hz,map_zero])
  have hp : (1:ℝ) ≤ 3/2 := by norm_num
  have hs : SameDivergence (grad ζ) (fun x => B x + -E x (grad ζ x)) := by
    intro φ hφ hc
    have h₁ := h φ hφ hc
    change pair _ φ = pair _ φ at h₁
    change pair _ φ = pair _ φ
    rw [pair_add hφ hc hp hp (hY.memLp_of_hasCompactSupport hYk)
      (hEY.memLp_of_hasCompactSupport hEk)] at h₁
    have hm : MemLp (fun x => -E x (grad ζ x)) (ENNReal.ofReal (3/2)) volume :=
      (hEY.memLp_of_hasCompactSupport hEk).neg
    rw [pair_add hφ hc hp hp (hB.memLp_of_hasCompactSupport hBk) hm,pair_neg]
    linarith
  have h₁ := dual_estimate hζ hk (hB.add hEY.neg) (hBk.add hEk.neg) hs
  have h₂ : eLpNorm (fun x => B x + -E x (grad ζ x)) (ENNReal.ofReal (3/2)) volume ≤
      eLpNorm B (ENNReal.ofReal (3/2)) volume +
        ENNReal.ofReal margin * eLpNorm (grad ζ) (ENNReal.ofReal (3/2)) volume := by
    refine (eLpNorm_add_le hB.aestronglyMeasurable hEY.neg.aestronglyMeasurable
      (ENNReal.one_le_ofReal.mpr hp)).trans (add_le_add_right ?_ _)
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ _
    filter_upwards [he] with x hx
    rw [Pi.neg_apply,norm_neg]
    exact ((E x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  set a := eLpNorm (grad ζ) (ENNReal.ofReal (3/2)) volume with ha
  set b := eLpNorm B (ENNReal.ofReal (3/2)) volume with hb
  have ht : a ≠ ⊤ := (hY.memLp_of_hasCompactSupport hYk).2.ne
  have hb' : b ≠ ⊤ := (hB.memLp_of_hasCompactSupport hBk).2.ne
  have hc := cost_nonneg 3
  have h₃ := h₁.trans (mul_le_mul_right h₂ _)
  have h₄ : a.toReal ≤ cost 3 * (b.toReal + margin * a.toReal) := by
    have h₅ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hb',ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht⟩)) h₃
    rwa [ENNReal.toReal_mul,ENNReal.toReal_add hb' (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal hc,ENNReal.toReal_ofReal margin_pos.le] at h₅
  have h₆ : margin * cost 3 * a.toReal ≤ 1/2 * a.toReal :=
    mul_le_mul_of_nonneg_right (margin_mul (by simp [exponents])) ENNReal.toReal_nonneg
  have h₇ : a.toReal ≤ 2 * cost 3 * b.toReal := by nlinarith
  rw [← ENNReal.ofReal_toReal ht,← ENNReal.ofReal_toReal hb',← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h₇

end Estimate

end Curvature.LeafHessian
