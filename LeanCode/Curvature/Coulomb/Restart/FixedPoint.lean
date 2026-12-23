import Curvature.Coulomb.Restart.Constants
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The intrinsic Coulomb gauge on a leaf

For Theorem `st:coulomb-restart:theorem`. The map `v ↦ -R_g(Γ + B_Γ(v))` sends the closed ball
of radius `r₁` of `X_g(𝔰𝔬(3))` to itself and is `3/8`-Lipschitz there, if the norm of `Γ` is at
most `η₁`. Its fixed point `φ` gives the rotation `O = e^φ` with
`div_g(O⁻¹ΓO + O⁻¹dO) = 0`.
-/

open Filter MeasureTheory Set Manifold IsManifold NormedSpace
open scoped ENNReal ContDiff Topology Manifold BoundedContinuousFunction RealInnerProductSpace
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Elliptic (H1 Form L2Field)
open Sobolev.Homogeneous (gradientClosure)
open Window (EquivalentNorm)

/-- The contraction principle on a closed ball for an equivalent norm. -/
theorem ball_fixedPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (N : EquivalentNorm E) {F : E → E} {r q : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) (hq₁ : q < 1)
    (h₁ : ∀ v, N.size v ≤ r → N.size (F v) ≤ r)
    (h₂ : ∀ v w, N.size v ≤ r → N.size w ≤ r → N.size (F v - F w) ≤ q * N.size (v - w)) :
    ∃! v, N.size v ≤ r ∧ v = F v := by
  let f : N.Space → N.Space := fun x => N.equiv.symm (F (N.equiv x))
  let s : Set N.Space := {x | N.size (N.equiv x) ≤ r}
  have hs : IsClosed s := isClosed_le (N.continuous.comp N.equiv.continuous) continuous_const
  have hm : MapsTo f s s := fun x hx => by
    change N.size (N.equiv (N.equiv.symm _)) ≤ r
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact h₁ _ hx
  have hd (x y : N.Space) : dist x y = N.size (N.equiv x - N.equiv y) := by
    rw [dist_eq_norm, N.norm_eq, map_sub]
  have hc : ContractingWith ⟨q, hq⟩ (hm.restrict f s s) := by
    refine ⟨by exact_mod_cast hq₁, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (f x) (f y) ≤ q * dist (x : N.Space) y
    rw [hd, hd]
    change N.size (N.equiv (N.equiv.symm _) - N.equiv (N.equiv.symm _)) ≤ _
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact h₂ _ _ x.2 y.2
  have h₀ : (0 : N.Space) ∈ s := by
    change N.size (N.equiv 0) ≤ r
    rw [map_zero, N.zero]
    exact hr
  obtain ⟨y, hy, he, -⟩ := hc.exists_fixedPoint' hs.isComplete hm h₀ (edist_ne_top _ _)
  refine ⟨N.equiv y, ⟨hy, ?_⟩, fun w hw => ?_⟩
  · have h : N.equiv (N.equiv.symm (F (N.equiv y))) = N.equiv y := congrArg N.equiv he
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.symm
  · have hy' : N.equiv y = F (N.equiv y) := by
      have h : N.equiv (N.equiv.symm (F (N.equiv y))) = N.equiv y := congrArg N.equiv he
      rw [ContinuousLinearEquiv.apply_symm_apply] at h
      exact h.symm
    have h := h₂ w (N.equiv y) hw.1 hy
    rw [← hw.2, ← hy'] at h
    have h₀ := N.nonneg (w - N.equiv y)
    have hz : N.size (w - N.equiv y) = 0 := by nlinarith
    exact sub_eq_zero.mp (N.eq_zero.mp hz)

section Arithmetic

/-- The first bound of the fixed-point map. -/
theorem flux_arith {R B e r p s : ℝ} (hR : 0 ≤ R) (hp : 0 ≤ p) (hpr : p ≤ r)
    (h₁ : R * B * e ≤ 1 / 8) (h₂ : R * B * r ≤ 1 / 8) (hB : 0 ≤ B)
    (hs : s ≤ R * (e + B * (e * p + p ^ 2))) : s ≤ R * e + 1 / 4 * p := by
  have h : R * B * p ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hpr (mul_nonneg hR hB)).trans h₂
  nlinarith [mul_le_mul_of_nonneg_right h₁ hp, mul_le_mul_of_nonneg_right h hp]

/-- The Lipschitz constant of the fixed-point map. -/
theorem lipschitz_arith {R B e r p q d s : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hp : p ≤ r) (hq : q ≤ r) (h₁ : R * B * e ≤ 1 / 8) (h₂ : R * B * r ≤ 1 / 8)
    (hs : s ≤ R * (B * (e + p + q) * d)) : s ≤ 3 / 8 * d := by
  have h₃ := (mul_le_mul_of_nonneg_left hp (mul_nonneg hR hB)).trans h₂
  have h₄ := (mul_le_mul_of_nonneg_left hq (mul_nonneg hR hB)).trans h₂
  have h : R * B * e + R * B * p + R * B * q ≤ 3 / 8 := by linarith
  have := mul_le_mul_of_nonneg_right h hd
  linarith

/-- The norm of the gauged connection. -/
theorem gauge_arith {R B e p s : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e) (he₁ : e ≤ 1)
    (hp : 0 ≤ p) (hpe : p ≤ 2 * R * e) (hs : s ≤ e + p + B * (e * p + p ^ 2)) :
    s + p ≤ (1 + 4 * R + B * (2 * R + 4 * R ^ 2)) * e := by
  have h₁ : e * p ≤ 2 * R * e := (mul_le_of_le_one_left hp he₁).trans hpe
  have h₂ : p ^ 2 ≤ 4 * R ^ 2 * e := by
    have h : p ^ 2 ≤ (2 * R * e) ^ 2 := pow_le_pow_left₀ hp hpe 2
    have h' : (2 * R * e) ^ 2 ≤ 4 * R ^ 2 * e := by
      have := mul_le_mul_of_nonneg_left he₁ (mul_nonneg (by positivity : 0 ≤ 4 * R ^ 2) he)
      nlinarith
    exact h.trans h'
  have h₃ : B * (e * p + p ^ 2) ≤ B * (2 * R * e + 4 * R ^ 2 * e) :=
    mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hB
  nlinarith

end Arithmetic

section Abstract

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The data of the contraction argument: a remainder `N` with the two estimates on the unit
ball, a bounded inverse `R` and constants with `2C_Rη₁ ≤ r ≤ 1` and `C_RC_Bη₁, C_RC_Br ≤ 1/8`. -/
structure Contraction (NP : EquivalentNorm P) (NQ : EquivalentNorm Q) (R : Q →L[ℝ] P)
    (N : Q → P → Q) (C_R C_B r η₁ : ℝ) : Prop where
  inverse : ∀ F, NP.size (R F) ≤ C_R * NQ.size F
  remainder : ∀ Γ φ, NP.size φ ≤ 1 →
    NQ.size (N Γ φ) ≤ C_B * (NQ.size Γ * NP.size φ + NP.size φ ^ 2)
  lipschitz : ∀ Γ φ ψ, NP.size φ ≤ 1 → NP.size ψ ≤ 1 → NQ.size (N Γ φ - N Γ ψ) ≤
    C_B * (NQ.size Γ + NP.size φ + NP.size ψ) * NP.size (φ - ψ)
  inverse_nonneg : 0 ≤ C_R
  remainder_nonneg : 0 ≤ C_B
  radius_pos : 0 < r
  radius_le : r ≤ 1
  threshold_le : η₁ ≤ 1
  radius : C_R * C_B * r ≤ 1 / 8
  threshold : C_R * C_B * η₁ ≤ 1 / 8
  two : 2 * C_R * η₁ ≤ r

namespace Contraction

variable {NP : EquivalentNorm P} {NQ : EquivalentNorm Q} {R : Q →L[ℝ] P} {N : Q → P → Q}
  {C_R C_B r η₁ : ℝ} (H : Contraction NP NQ R N C_R C_B r η₁) {Γ : Q}

include H

omit [CompleteSpace P] in
theorem size_le {η : ℝ} (hη : NQ.size Γ ≤ η) (hη₁ : η ≤ η₁) {v : P} (hv : NP.size v ≤ r) :
    NP.size (-(R (Γ + N Γ v))) ≤ C_R * η + 1 / 4 * NP.size v := by
  have p₀ := NP.nonneg v
  have hR := H.inverse_nonneg
  have hB := H.remainder_nonneg
  have h₁ := H.remainder Γ v (hv.trans H.radius_le)
  rw [NP.neg]
  refine flux_arith hR p₀ hv ((mul_le_mul_of_nonneg_left hη₁ (mul_nonneg hR hB)).trans
    H.threshold) H.radius hB ((H.inverse _).trans (mul_le_mul_of_nonneg_left ?_ hR))
  refine (NQ.add_le _ _).trans (add_le_add hη (h₁.trans (mul_le_mul_of_nonneg_left ?_ hB)))
  exact add_le_add (mul_le_mul_of_nonneg_right hη p₀) le_rfl

omit [CompleteSpace P] in
theorem map_lipschitz (hΓ : NQ.size Γ ≤ η₁) {v w : P} (hv : NP.size v ≤ r)
    (hw : NP.size w ≤ r) : NP.size (-(R (Γ + N Γ v)) - -(R (Γ + N Γ w))) ≤
      3 / 8 * NP.size (v - w) := by
  have hR := H.inverse_nonneg
  have hB := H.remainder_nonneg
  have h₁ := H.lipschitz Γ v w (hv.trans H.radius_le) (hw.trans H.radius_le)
  have e : -(R (Γ + N Γ v)) - -(R (Γ + N Γ w)) = -(R (N Γ v - N Γ w)) := by
    rw [map_add, map_add, map_sub]
    abel
  rw [e, NP.neg]
  exact lipschitz_arith hR hB (NP.nonneg _) hv hw
    ((mul_le_mul_of_nonneg_left hΓ (mul_nonneg hR hB)).trans H.threshold)
    H.radius ((H.inverse _).trans (mul_le_mul_of_nonneg_left h₁ hR))

theorem exists_unique (hΓ : NQ.size Γ ≤ η₁) :
    ∃! φ : P, NP.size φ ≤ r ∧ φ = -(R (Γ + N Γ φ)) := by
  refine ball_fixedPoint NP (F := fun v => -(R (Γ + N Γ v))) H.radius_pos.le (by norm_num)
    (by norm_num : (3 / 8 : ℝ) < 1) (fun v hv => ?_) fun v w hv hw => H.map_lipschitz hΓ hv hw
  have h₁ := H.size_le le_rfl hΓ hv
  have h₃ := (mul_le_mul_of_nonneg_left hΓ (mul_nonneg zero_le_two H.inverse_nonneg)).trans H.two
  have h₄ := H.radius_pos
  exact h₁.trans (by linarith)

omit [CompleteSpace P] in
theorem solution_le {η : ℝ} (hη : NQ.size Γ ≤ η) (hη₁ : η ≤ η₁) {φ : P} (hφ : NP.size φ ≤ r)
    (h : φ = -(R (Γ + N Γ φ))) :
    NP.size φ ≤ 2 * C_R * η ∧ NP.size φ ≤ 2 / 3 * r ∧ NP.size φ < r := by
  have h₁ := H.size_le hη hη₁ hφ
  rw [← h] at h₁
  have h₀ := (NQ.nonneg Γ).trans hη
  have h₂ := (mul_le_mul_of_nonneg_left hη₁ (mul_nonneg zero_le_two H.inverse_nonneg)).trans H.two
  have h₄ := H.radius_pos
  have h₅ := mul_nonneg H.inverse_nonneg h₀
  refine ⟨by linarith, by linarith, by linarith⟩

omit [CompleteSpace P] in
/-- The norm of `Dφ + Γ + N(φ)`. -/
theorem total_le {D : P →L[ℝ] Q} (hD : ∀ v, NQ.size (D v) = NP.size v) {η : ℝ}
    (hη : NQ.size Γ ≤ η) (hη₁ : η ≤ η₁) {φ : P} (hφ : NP.size φ ≤ r)
    (h : φ = -(R (Γ + N Γ φ))) : NQ.size (D φ + (Γ + N Γ φ)) + NP.size φ ≤
      (1 + 4 * C_R + C_B * (2 * C_R + 4 * C_R ^ 2)) * η := by
  have p₀ := NP.nonneg φ
  have hB := H.remainder_nonneg
  have h₁ := H.remainder Γ φ (hφ.trans H.radius_le)
  have h₂ := (NQ.add_le (Γ + D φ) (N Γ φ)).trans (add_le_add (NQ.add_le Γ (D φ)) le_rfl)
  rw [hD] at h₂
  rw [← add_assoc, add_comm (D φ) Γ]
  refine gauge_arith hB ((NQ.nonneg Γ).trans hη) (hη₁.trans H.threshold_le) p₀
    (H.solution_le hη hη₁ hφ h).1 (h₂.trans ?_)
  refine add_le_add (add_le_add hη le_rfl) (h₁.trans (mul_le_mul_of_nonneg_left ?_ hB))
  exact add_le_add (mul_le_mul_of_nonneg_right hη p₀) le_rfl

omit [CompleteSpace P] in
theorem remainder_zero (Γ : Q) : N Γ 0 = 0 := by
  have h := H.remainder Γ 0 (NP.zero.trans_le zero_le_one)
  rw [NP.zero, mul_zero, zero_pow two_ne_zero, add_zero, mul_zero] at h
  exact NQ.eq_zero.mp (le_antisymm h (NQ.nonneg _))

theorem solution_zero (hΓ : NQ.size Γ ≤ η₁) (hd : R Γ = 0) {φ : P} (hφ : NP.size φ ≤ r)
    (h : φ = -(R (Γ + N Γ φ))) : φ = 0 := by
  refine (H.exists_unique hΓ).unique ⟨hφ, h⟩ ⟨NP.zero.trans_le H.radius_pos.le, ?_⟩
  rw [H.remainder_zero, add_zero, hd, neg_zero]

end Contraction
end Abstract

namespace RegularLeaf

variable {C_S K : ℝ} (S : RegularLeaf C_S K)

/-- The fixed-point map `v ↦ -R_g(Γ + B_Γ(v))`. -/
def gaugeMap (Γ : SkewH) (v : SkewX) : SkewX := -(S.inverse Skew₃ (Γ + skewRemainder Γ v))

/-- The contraction data of a leaf. -/
theorem gauge_contraction (hC : 1 ≤ C_S) : Contraction (P := SkewX) (Q := SkewH)
    (S.normX Skew₃) (S.normH Skew₃) (S.inverse Skew₃) skewRemainder (inverseConstant C_S K)
      (remainderConstant C_S) (gaugeRadius C_S K) (gaugeThreshold C_S K) where
  inverse F := S.inverse_size F
  remainder Γ _ h := S.skewRemainder_size Γ h
  lipschitz Γ _ _ h h' := S.skewRemainder_lipschitz Γ h h'
  inverse_nonneg := zero_le_one.trans (inverseConstant_one_le hC)
  remainder_nonneg := zero_le_one.trans (remainderConstant_one_le hC)
  radius_pos := gaugeRadius_pos hC
  radius_le := gaugeRadius_le_one
  threshold_le := gaugeThreshold_le_one
  radius := radius_eighth hC
  threshold := threshold_eighth hC
  two := threshold_radius hC

/-- The gauged connection `O⁻¹ΓO + O⁻¹dO = dφ + B(φ,Γ)` as a class. -/
def _root_.Curvature.Coulomb.gaugedClass (φ : SkewX) (Γ : SkewH) : SkewH :=
  dX Skew₃ φ + skewFlux φ Γ

theorem _root_.Curvature.Coulomb.add_skewRemainder (Γ : SkewH) (v : SkewX) :
    Γ + skewRemainder Γ v = skewFlux v Γ := add_sub_cancel Γ (skewFlux v Γ)

theorem _root_.Curvature.Coulomb.value_neg_H {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (F : H1 ℝ W) : (-F).value = -F.value :=
  (valueH W).map_neg F

theorem _root_.Curvature.Coulomb.gradient_zero_X {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] : (0 : Elliptic.X ℝ W).gradient = 0 := rfl

/-- The gradient as a bounded map into `L²`. -/
theorem _root_.Curvature.Coulomb.gradient_zero_iff {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (T : Submodule ℝ (L2Field (Form W)))
    (A : L2Field (Form W) →L[ℝ] L2Field (Form W)) (F : L2Field (Form W)) (h : A F ∈ T) :
    A ((0 : Elliptic.X ℝ W).gradient - F) ∈ T := by
  rw [gradient_zero_X, zero_sub, map_neg]
  exact neg_mem h

theorem _root_.Curvature.Coulomb.gaugedClass_value (φ : SkewX) (Γ : SkewH) :
    (gaugedClass φ Γ).value = φ.gradient + (skewFlux φ Γ).value :=
  value_add_H (dX Skew₃ φ) (skewFlux φ Γ)

/-- The weak equation `div F = 0` in the coordinate classes. -/
theorem divergence_zero_iff (F : L2Field (Form Skew₃)) :
    (∀ w : Tests X Skew₃, divergence S.riem (fieldOne F) w = 0) ↔
      S.fluxL Skew₃ F ∈ (gradientClosure ℝ Skew₃)ᗮ := by
  have hz (w : Tests X Skew₃) :
      divergence S.riem (fieldOne (0 : L2Field (Form Skew₃))) w = 0 := by
    rw [S.divergence_flux, map_zero, inner_zero_left, neg_zero]
  have hd := S.divergence_iff F 0
  rw [sub_zero] at hd
  exact ⟨fun h => hd.mp fun w => (h w).trans (hz w).symm,
    fun h w => (hd.mpr h w).trans (hz w)⟩

theorem _root_.Curvature.Coulomb.class_add_neg {W : Type*} [AddCommGroup W] {a b c : W}
    (h : c = -b) : a + b = a - c := by
  rw [h, sub_neg_eq_add]

theorem inverse_fixed {F : SkewH} {φ : SkewX} (h : φ = S.inverse Skew₃ F) :
    S.fluxL Skew₃ (φ.gradient - F.value) ∈ (gradientClosure ℝ Skew₃)ᗮ := by
  subst h
  exact S.inverse_spec F

/-- The gauged connection has vanishing divergence if and only if `φ` solves the fixed-point
equation. -/
theorem gaugeMap_iff (Γ : SkewH) (φ : SkewX) : φ = S.gaugeMap Γ φ ↔
    ∀ w : Tests X Skew₃, divergence S.riem (fieldOne (gaugedClass φ Γ).value) w = 0 := by
  have e : S.gaugeMap Γ φ = S.inverse Skew₃ (-(skewFlux φ Γ)) :=
    (congrArg (fun F : SkewH => -(S.inverse Skew₃ F)) (add_skewRemainder Γ φ)).trans
      ((S.inverse Skew₃).map_neg _).symm
  have h₂ : (gaugedClass φ Γ).value = φ.gradient - (-(skewFlux φ Γ)).value :=
    (gaugedClass_value φ Γ).trans (class_add_neg (value_neg_H (skewFlux φ Γ)))
  have h₃ := iff_of_eq (congrArg (fun G : L2Field (Form Skew₃) =>
    S.fluxL Skew₃ G ∈ (gradientClosure ℝ Skew₃)ᗮ) h₂)
  have h₁ : φ = S.gaugeMap Γ φ ↔ φ = S.inverse Skew₃ (-(skewFlux φ Γ)) :=
    iff_of_eq (congrArg (fun v : SkewX => φ = v) e)
  exact h₁.trans (Iff.trans ⟨fun h => inverse_fixed S h, fun h => S.inverse_unique h⟩
    (h₃.symm.trans (S.divergence_zero_iff _).symm))

/-- The inverse of a form with vanishing divergence. -/
theorem inverse_zero {Γ : SkewH}
    (hd : ∀ w : Tests X Skew₃, divergence S.riem (fieldOne Γ.value) w = 0) :
    S.inverse Skew₃ Γ = 0 := by
  have h := gradient_zero_iff (gradientClosure ℝ Skew₃)ᗮ (S.fluxL Skew₃) Γ.value
    ((S.divergence_zero_iff Γ.value).mp hd)
  exact (S.inverse_unique h).symm

end RegularLeaf

/-- The rotation of a class of `X` tends to the identity at infinity. -/
theorem rotation_infinity (φ : SkewX) :
    Tendsto (fun x => exp (φ.representative x : Mat₃)) (cocompact X) (𝓝 1) := by
  have h : Tendsto (fun x => skewInclusion (φ.representative x)) (cocompact X) (𝓝 0) := by
    have := (skewInclusion.continuous.tendsto 0).comp φ.representative_decay
    rwa [map_zero] at this
  have he := (Elliptic.Gauge.exp_smooth (A := Mat₃)).continuous.tendsto 0
  rw [exp_zero] at he
  exact he.comp h

end Curvature.Coulomb
