import Curvature.LowReference.Prefix.CurvatureTrilinear
import Curvature.LowReference.Prefix.Prefix
import Curvature.ProductSlab.Sources.MixedRules
import Curvature.Strategy.PrefixInputs.Flux
import Curvature.Strategy.Provisional.FluxCut

/-!
# Curvature improvement on the fixed regions

Lemma `st:fd180-2:curvature`. On a prefix let `W = ∫_𝓜 |∑_{ij} Q_{ij00}k^{ij}| dV` be finite. Then
`Φ₁(S) + Φ₂(S) ≤ C(ε + m^{3/2} + √W)`, where C depends only on the low choices. The energy of a
leaf and the flux through a characteristic face are both bounded by the regional balance of the
current `-Q(·,T,T,T)^♯` from the initial cap: the initial energy is at most `ε²/8`, the acceleration
is at most `Cm` and contributes `Cm³`, and the second form contributes `3W`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.NormalRecord

open Angular (Sphere)
open Initial.Annulus (Parameters)
open Optical.Lapse
open Optical.NormalData (Sign)
open Strategy.Provisional (PhasePair)

universe u

section Arithmetic

/-- The three contributions in terms of the square of `5C₀(ε + m^{3/2} + √w)`. -/
private theorem real_arithmetic {C₀ ε m s w : ℝ} (hC : 1 ≤ C₀) (hε : 0 ≤ ε) (hm : 0 ≤ m)
    (hs₀ : 0 ≤ s) (hs : s ≤ 1) (hw : 0 ≤ w) :
    1/8 * ε^2 + (3*(2*(C₀*m)) * (1/8 * m^2 * s) + 3 * w) ≤
      1/8 * (5*C₀*(ε + m^(3/2:ℝ) + √w))^2 := by
  have hr : 0 ≤ m^(3/2:ℝ) := Real.rpow_nonneg hm _
  have h₁ : (m^(3/2:ℝ))^2 = m^3 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hm,← Real.rpow_natCast]
    norm_num
  have h₂ : √w^2 = w := Real.sq_sqrt hw
  have h₃ : ε^2 + m^3 + w ≤ (ε + m^(3/2:ℝ) + √w)^2 := by
    rw [← h₁]
    nlinarith only [h₂,mul_nonneg hε hr,mul_nonneg hε (Real.sqrt_nonneg w),
      mul_nonneg hr (Real.sqrt_nonneg w)]
  have h₄ : m^3 * s ≤ m^3 := mul_le_of_le_one_right (pow_nonneg hm 3) hs
  have h₅ : C₀ ≤ C₀^2 := by nlinarith only [hC]
  have h₆ : C₀^2 * (ε^2 + m^3 + w) ≤ C₀^2 * (ε + m^(3/2:ℝ) + √w)^2 :=
    mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)
  have h₇ : C₀ * (m^3*s) ≤ C₀^2 * m^3 :=
    mul_le_mul h₅ h₄ (mul_nonneg (pow_nonneg hm 3) hs₀) (sq_nonneg _)
  have h₈ : ε^2 ≤ C₀^2 * ε^2 := le_mul_of_one_le_left (sq_nonneg _) (hC.trans h₅)
  have h₉ : w ≤ C₀^2 * w := le_mul_of_one_le_left hw (hC.trans h₅)
  nlinarith only [h₆,h₇,h₈,h₉,pow_nonneg hm 3,sq_nonneg ε,sq_nonneg C₀,
    mul_nonneg (sq_nonneg C₀) (pow_nonneg hm 3)]

private theorem extended_arithmetic {X W : ℝ≥0∞} {C₀ ε m s : ℝ} (hC : 1 ≤ C₀) (hε : 0 ≤ ε)
    (hm : 0 ≤ m) (hs₀ : 0 ≤ s) (hs : s ≤ 1) (hX : X ≤ ENNReal.ofReal ε) (hW : W ≠ ⊤) :
    ENNReal.ofReal (1/8) * X^2 + (ENNReal.ofReal (3*(2*(C₀*m))) *
      ENNReal.ofReal (1/8 * m^2 * s) + 3 * W) ≤ ENNReal.ofReal (1/8) *
        ENNReal.ofReal (5*C₀*(ε + m^(3/2:ℝ) + √W.toReal))^2 := by
  have hC₀ : 0 ≤ C₀ := zero_le_one.trans hC
  have hy : 0 ≤ 5*C₀*(ε + m^(3/2:ℝ) + √W.toReal) :=
    mul_nonneg (by positivity) (add_nonneg (add_nonneg hε (Real.rpow_nonneg hm _))
      (Real.sqrt_nonneg _))
  have h₃ : (3:ℝ≥0∞) * W = ENNReal.ofReal (3 * W.toReal) := by
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_toReal hW,ENNReal.ofReal_ofNat]
  have hX' : ENNReal.ofReal (1/8) * X^2 ≤ ENNReal.ofReal (1/8 * ε^2) := by
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_pow hε]
    gcongr
  rw [h₃,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_pow hy,← ENNReal.ofReal_mul (by norm_num)]
  refine (add_le_add hX' le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (real_arithmetic hC hε hm hs₀ hs ENNReal.toReal_nonneg)

private theorem square_root {X Y Z : ℝ≥0∞} (h : ENNReal.ofReal (1/8) * X^2 ≤ Z)
    (h' : Z ≤ ENNReal.ofReal (1/8) * Y^2) : X ≤ Y := by
  have h₀ : ENNReal.ofReal (1/8) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).mp
    ((ENNReal.mul_le_mul_iff_right h₀ ENNReal.ofReal_ne_top).mp (h.trans h'))

end Arithmetic

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

namespace Prefix
variable {Q : PrefixChoices p} {M d ε : ℝ} (N : Prefix.{u} Q M d ε)

/-- The integral `W = ∫_𝓜 |∑_{ij} Q_{ij00}k^{ij}| dV`. -/
def trilinearIntegral : ℝ≥0∞ :=
  ∫⁻ y, ‖N.record.datum.R.S.trilinear y‖ₑ ∂N.record.datum.R.S.dM

/-- The bound `5C₀(ε + m^{3/2} + √W)` with the constant C₀ of the exterior estimates. -/
def curvatureBound : ℝ :=
  5 * Q.low.exterior.C * (ε + (M*ε)^(3/2:ℝ) + √N.trilinearIntegral.toReal)

variable {N}

/-- The bounds of the energy on every closed leaf and of the flux through every full face. -/
theorem curvature_le (h : N.trilinearIntegral < ⊤) :
    (∀ t ∈ Icc 0 N.record.S, N.record.datum.framed.leafSize t 2 N.record.datum.framed.R ≤
      ENNReal.ofReal N.curvatureBound) ∧ ∀ (σ : Sign) (θ : Sphere) (v : ℝ),
        (N.record.datum.R.phases.inLabels N.record.datum.R.label).flux σ θ v 0 ≤
          ENNReal.ofReal N.curvatureBound := by
  let B := N.record.datum.framed
  let m : ℝ := M*ε
  obtain ⟨K,D⟩ := N.record.balance_data
  have hS : N.record.S ≤ 1 := N.record.length.2
  have hm : 0 ≤ m := N.record.q.m_pos.le
  have hC := Q.low.exterior.one_le_C
  have ha₀ : 0 ≤ 2*(Q.low.exterior.C*m) :=
    mul_nonneg zero_le_two (mul_nonneg (zero_le_one.trans hC) hm)
  have ha : ∀ z ∈ slab N.record.S, Framed.len B.aa z ≤ 2*(Q.low.exterior.C*m) := fun z hz =>
    (B.aa_le hz (N.record.outputs.lapse z hz).1).trans
      (mul_le_mul_of_nonneg_left ((N.record.slope_le hz.1).2 z.2) zero_le_two)
  have hR : ∀ t ∈ Icc 0 N.record.S, B.leafSize t 2 B.R ≤ ENNReal.ofReal m := fun t ht => by
    have h := B.leaf_bound (fun i => (B.R_smooth i).continuousOn) (p := 2) (by norm_num) ht
    rw [ENNReal.ofReal_ofNat] at h
    exact h.trans N.record.normalData.curvature
  have hb : D.bound (2*(Q.low.exterior.C*m)) m ≤
      ENNReal.ofReal (1/8) * ENNReal.ofReal N.curvatureBound ^ 2 := by
    rw [Framed.BalanceData.bound,← N.record.trilinear_volume D]
    exact extended_arithmetic hC N.record.scale.1.le hm N.record.length.1.le hS N.initial h.ne
  refine ⟨fun t ht => ?_,fun σ θ v => ?_⟩
  · rcases ht.1.eq_or_lt with rfl | h₀
    · exact square_root le_self_add hb
    · exact square_root (D.leaf_energy ha₀ ha hm hR ⟨h₀,ht.2⟩) hb
  · exact square_root ((mul_le_mul_left (ENNReal.ofReal_le_ofReal (by norm_num)) _).trans
      (D.face_flux _ hS σ θ v ha₀ ha hm hR)) hb

end Prefix

/-- The flux over a later birth is at most the flux over the birth zero. -/
theorem flux_birth {S : ℝ} {B : Framed S} (P : PhasePair B) (σ : Sign) (θ : Sphere) (v : ℝ)
    {r : ℝ} (hr : 0 ≤ r) : P.flux σ θ v r ≤ P.flux σ θ v 0 :=
  eLpNorm_mono_measure _ (Measure.restrict_mono_set _ fun q (hq : q.1.val ∈ Icc r S) =>
    ⟨hr.trans hq.1,hq.2⟩)

/-- **Lemma** `st:fd180-2:curvature`. On a prefix with finite `W = ∫_𝓜 |∑_{ij} Q_{ij00}k^{ij}| dV`
the curvature norm and the fluxes through all fixed faces satisfy
`Φ₁(S) + Φ₂(S) ≤ C(ε + m^{3/2} + √W)` with C depending only on the low choices. -/
theorem curvature_improvement (Q : PrefixChoices p) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {M d ε : ℝ} (N : Prefix.{u} Q M d ε), N.trilinearIntegral < ⊤ →
      N.record.datum.R.Φ N.record.length.1 le_rfl (some .b1) +
        N.record.datum.R.Φ N.record.length.1 le_rfl (some .b2) ≤
      ENNReal.ofReal (C * (ε + (M*ε)^(3/2:ℝ) + √N.trilinearIntegral.toReal)) := by
  have hC := Q.low.exterior.one_le_C
  refine ⟨10*Q.low.exterior.C,by linarith,fun {M d ε} N hW => ?_⟩
  obtain ⟨h₁,h₂⟩ := N.curvature_le hW
  let R := N.record.datum.R
  have hb : 0 ≤ N.curvatureBound := mul_nonneg (by positivity) (add_nonneg (add_nonneg
    N.record.scale.1.le (Real.rpow_nonneg N.record.q.m_pos.le _)) (Real.sqrt_nonneg _))
  have e₁ : R.Φ N.record.length.1 le_rfl (some .b1) ≤ ENNReal.ofReal N.curvatureBound := by
    refine (R.S.Φ_b1 (𝒯 := R.phases.fixed) N.record.length.1 le_rfl).trans_le ?_
    refine (R.S.framed_norms R.label ⊤ 2).1.symm.trans_le ?_
    exact Fields.mixed_top_of_leaf h₁
  have e₂ : R.Φ N.record.length.1 le_rfl (some .b2) ≤ ENNReal.ofReal N.curvatureBound := by
    refine iSup_le fun σ => iSup_le fun θ => iSup_le fun v => iSup₂_le fun r hr => ?_
    have hS : N.record.S ∈ Ioc 0 R.S.τ := ⟨N.record.length.1,le_rfl⟩
    refine (R.phases.prefix_curvature R.label hS σ θ v r).symm.trans_le ?_
    exact (((R.phases.inLabels R.label).cut_flux hS σ θ v r).trans
      (flux_birth _ σ θ v hr.1)).trans (h₂ σ θ v)
  refine (add_le_add e₁ e₂).trans_eq ?_
  rw [← ENNReal.ofReal_add hb hb,Prefix.curvatureBound]
  exact congrArg ENNReal.ofReal (by ring)

end Curvature.NormalRecord
