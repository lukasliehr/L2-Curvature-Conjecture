import Curvature.Coulomb.Restart.WeakFlux

/-!
# One smooth flux in coordinate and intrinsic norms

Lemma `st:coulomb-restart:remainder`. The classes `X_g(𝔰𝔬(3))` and `H¹_ext(g;𝔰𝔬(3))` of a leaf are
the coordinate spaces with the equivalent intrinsic norms. The flux
`B(v,Γ) = C(v)Γ + (M(v) - I)dv` is given pointwise by `C(z)H = e^{-z}He^z` and
`M(z)H = ∫₀¹ e^{-rz}He^{rz} dr` in the continuous representative of `v`. It is smooth in both
norms, satisfies `O⁻¹ΓO + O⁻¹dO = dv + B(v,Γ)` for `O = e^v`, and `B(v,Γ) - Γ` has the two
estimates with the constant `1 + Le^L`, `L = 2(4C^{3/2} + (1+C)²)`.
-/

open Filter MeasureTheory Set Manifold IsManifold NormedSpace
open scoped ENNReal ContDiff Topology Manifold BoundedContinuousFunction RealInnerProductSpace
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Elliptic (H1 Form L2Field)

/-- `L = 2(4C^{3/2} + (1+C)²)`. -/
def remainderRate (C : ℝ) : ℝ := 2 * (4 * C ^ (3 / 2 : ℝ) + (1 + C) ^ 2)

/-- `C_B' = 1 + Le^L`. -/
def remainderConstant (C : ℝ) : ℝ := 1 + remainderRate C * Real.exp (remainderRate C)

theorem remainderRate_eq (C : ℝ) : actionRate 2 C = remainderRate C := rfl

/-- The classes of `X_g(𝔰𝔬(3))`. -/
abbrev SkewX := Elliptic.X ℝ Skew₃

/-- The classes of `H¹_ext(g;𝔰𝔬(3))`. -/
abbrev SkewH := H1 ℝ (Form Skew₃)

/-- The flux `B(v,Γ) = C(v)Γ + (M(v) - I)dv` for the internal action of `𝔰𝔬(3)`. -/
def skewFlux (v : SkewX) (Γ : SkewH) : SkewH := gaugeFlux bracket v Γ

/-- The remainder `B(v,Γ) - Γ`. -/
def skewRemainder (Γ : SkewH) (v : SkewX) : SkewH := skewFlux v Γ - Γ

theorem skewFlux_smooth : ContDiff ℝ ∞ fun p : SkewX × SkewH => skewFlux p.1 p.2 :=
  gaugeFlux_smooth bracket

/-- The pointwise formula of the flux. -/
theorem skewFlux_ae (v : SkewX) (Γ : SkewH) : ∀ᵐ x, ∀ j,
    ((skewFlux v Γ).value x j : Mat₃) =
      exp (-(v.representative x : Mat₃)) * (Γ.value x j : Mat₃) * exp (v.representative x : Mat₃) +
        ((∫ r in (0:ℝ)..1, exp (-(r • (v.representative x : Mat₃))) * (v.gradient x j : Mat₃) *
          exp (r • (v.representative x : Mat₃))) - (v.gradient x j : Mat₃)) := by
  filter_upwards [gaugeFlux_ae (ι := skewInclusion.toContinuousLinearMap) bracket_coe v Γ]
    with x hx j
  have h := hx j
  rw [Elliptic.Gauge.C_apply, Elliptic.Gauge.M_apply] at h
  exact h

/-- The differential of the rotation `e^v`. -/
def rotationGradient (v : SkewX) : L2Field (Form Mat₃) :=
  expGradient bracket skewInclusion.toContinuousLinearMap v

theorem rotation_weak (S : CoordinateLeaf) (v : SkewX) :
    WeakCov S.g (function fun x => exp (v.representative x : Mat₃))
      (fieldOne (rotationGradient v)) :=
  weak_exponential (ι := skewInclusion.toContinuousLinearMap) bracket_coe S v

/-- The flux identity `O⁻¹ΓO + O⁻¹dO = dv + B(v,Γ)` for `O = e^v`. -/
theorem skewFlux_identity (v : SkewX) (Γ : SkewH) : ∀ᵐ x, ∀ j,
    exp (-(v.representative x : Mat₃)) * (Γ.value x j : Mat₃) * exp (v.representative x : Mat₃) +
        exp (-(v.representative x : Mat₃)) * rotationGradient v x j =
      (v.gradient x j : Mat₃) + ((skewFlux v Γ).value x j : Mat₃) :=
  flux_identity (ι := skewInclusion.toContinuousLinearMap) bracket_coe v Γ

namespace RegularLeaf

variable {C_S K : ℝ} (S : RegularLeaf C_S K)

/-- The flux in the intrinsic norms of a leaf. -/
def intrinsicFlux (p : (S.normX Skew₃).Space × (S.normH Skew₃).Space) : (S.normH Skew₃).Space :=
  (S.normH Skew₃).equiv.symm (skewFlux ((S.normX Skew₃).equiv p.1) ((S.normH Skew₃).equiv p.2))

theorem intrinsicFlux_smooth : ContDiff ℝ ∞ S.intrinsicFlux := by
  have h₁ : ContDiff ℝ ∞ fun p : (S.normX Skew₃).Space × (S.normH Skew₃).Space =>
      ((S.normX Skew₃).equiv p.1, (S.normH Skew₃).equiv p.2) :=
    ((S.normX Skew₃).equiv.contDiff.comp contDiff_fst).prodMk
      ((S.normH Skew₃).equiv.contDiff.comp contDiff_snd)
  exact (S.normH Skew₃).equiv.symm.contDiff.comp (skewFlux_smooth.comp h₁)

theorem skewRemainder_size (Γ : SkewH) {φ : SkewX} (hφ : (S.normX Skew₃).size φ ≤ 1) :
    (S.normH Skew₃).size (skewRemainder Γ φ) ≤ remainderConstant C_S *
      ((S.normH Skew₃).size Γ * (S.normX Skew₃).size φ + (S.normX Skew₃).size φ ^ 2) :=
  S.remainder_size zero_le_two bracket_le Γ hφ

theorem skewRemainder_lipschitz (Γ : SkewH) {φ ψ : SkewX} (hφ : (S.normX Skew₃).size φ ≤ 1)
    (hψ : (S.normX Skew₃).size ψ ≤ 1) :
    (S.normH Skew₃).size (skewRemainder Γ φ - skewRemainder Γ ψ) ≤ remainderConstant C_S *
      ((S.normH Skew₃).size Γ + (S.normX Skew₃).size φ + (S.normX Skew₃).size ψ) *
        (S.normX Skew₃).size (φ - ψ) :=
  S.remainder_lipschitz zero_le_two bracket_le Γ hφ hψ

/-- Lemma `st:coulomb-restart:remainder` on a leaf with the constant `C_S` of the Sobolev
inequality. -/
theorem flux_remainder :
    (∀ (v : SkewX) (Γ : SkewH), ∀ᵐ x, ∀ j, ((skewFlux v Γ).value x j : Mat₃) =
      exp (-(v.representative x : Mat₃)) * (Γ.value x j : Mat₃) * exp (v.representative x : Mat₃) +
        ((∫ r in (0:ℝ)..1, exp (-(r • (v.representative x : Mat₃))) * (v.gradient x j : Mat₃) *
          exp (r • (v.representative x : Mat₃))) - (v.gradient x j : Mat₃))) ∧
    (ContDiff ℝ ∞ fun p : SkewX × SkewH => skewFlux p.1 p.2) ∧
    (ContDiff ℝ ∞ fun p : (S.normX Skew₃).Space × (S.normH Skew₃).Space =>
      (S.normH Skew₃).equiv.symm
        (skewFlux ((S.normX Skew₃).equiv p.1) ((S.normH Skew₃).equiv p.2))) ∧
    (∀ (v : SkewX) (Γ : SkewH), ∃ dO : L2Field (Form Mat₃),
      WeakCov S.g (function fun x => exp (v.representative x : Mat₃)) (fieldOne dO) ∧
      ∀ᵐ x, ∀ j,
        exp (-(v.representative x : Mat₃)) * (Γ.value x j : Mat₃) *
            exp (v.representative x : Mat₃) +
          exp (-(v.representative x : Mat₃)) * dO x j =
            (v.gradient x j : Mat₃) + ((skewFlux v Γ).value x j : Mat₃)) ∧
    ∀ (Γ : SkewH) (φ ψ : SkewX), (S.normX Skew₃).size φ ≤ 1 → (S.normX Skew₃).size ψ ≤ 1 →
      (S.normH Skew₃).size (skewRemainder Γ φ) ≤ remainderConstant C_S *
        ((S.normH Skew₃).size Γ * (S.normX Skew₃).size φ + (S.normX Skew₃).size φ ^ 2) ∧
      (S.normH Skew₃).size (skewRemainder Γ φ - skewRemainder Γ ψ) ≤ remainderConstant C_S *
        ((S.normH Skew₃).size Γ + (S.normX Skew₃).size φ + (S.normX Skew₃).size ψ) *
          (S.normX Skew₃).size (φ - ψ) :=
  ⟨skewFlux_ae, skewFlux_smooth, S.intrinsicFlux_smooth,
    fun v Γ => ⟨rotationGradient v, rotation_weak S.toCoordinateLeaf v, skewFlux_identity v Γ⟩,
    fun Γ _ _ hφ hψ => ⟨S.skewRemainder_size Γ hφ, S.skewRemainder_lipschitz Γ hφ hψ⟩⟩

end RegularLeaf

/-- Lemma `st:coulomb-restart:remainder` on the leaves of a window, possibly a singleton. The
flux is the same map for all leaves. -/
theorem WindowData.flux_remainder {a b C_S K C_A : ℝ} (D : WindowData a b C_S K C_A) {t : ℝ}
    (ht : t ∈ Icc a b) :
    (∀ (v : SkewX) (Γ : SkewH), ∀ᵐ x, ∀ j, ((skewFlux v Γ).value x j : Mat₃) =
      exp (-(v.representative x : Mat₃)) * (Γ.value x j : Mat₃) * exp (v.representative x : Mat₃) +
        ((∫ r in (0:ℝ)..1, exp (-(r • (v.representative x : Mat₃))) * (v.gradient x j : Mat₃) *
          exp (r • (v.representative x : Mat₃))) - (v.gradient x j : Mat₃))) ∧
    (ContDiff ℝ ∞ fun p : SkewX × SkewH => skewFlux p.1 p.2) ∧
    (ContDiff ℝ ∞ fun p : ((D.leaf ht).normX Skew₃).Space × ((D.leaf ht).normH Skew₃).Space =>
      ((D.leaf ht).normH Skew₃).equiv.symm
        (skewFlux (((D.leaf ht).normX Skew₃).equiv p.1) (((D.leaf ht).normH Skew₃).equiv p.2))) ∧
    (∀ (v : SkewX) (Γ : SkewH), ∃ dO : L2Field (Form Mat₃),
      WeakCov (D.metric t) (function fun x => exp (v.representative x : Mat₃)) (fieldOne dO) ∧
      ∀ᵐ x, ∀ j,
        exp (-(v.representative x : Mat₃)) * (Γ.value x j : Mat₃) *
            exp (v.representative x : Mat₃) +
          exp (-(v.representative x : Mat₃)) * dO x j =
            (v.gradient x j : Mat₃) + ((skewFlux v Γ).value x j : Mat₃)) ∧
    ∀ (Γ : SkewH) (φ ψ : SkewX), ((D.leaf ht).normX Skew₃).size φ ≤ 1 →
      ((D.leaf ht).normX Skew₃).size ψ ≤ 1 →
      ((D.leaf ht).normH Skew₃).size (skewRemainder Γ φ) ≤ remainderConstant C_S *
        (((D.leaf ht).normH Skew₃).size Γ * ((D.leaf ht).normX Skew₃).size φ +
          ((D.leaf ht).normX Skew₃).size φ ^ 2) ∧
      ((D.leaf ht).normH Skew₃).size (skewRemainder Γ φ - skewRemainder Γ ψ) ≤
        remainderConstant C_S * (((D.leaf ht).normH Skew₃).size Γ +
          ((D.leaf ht).normX Skew₃).size φ + ((D.leaf ht).normX Skew₃).size ψ) *
            ((D.leaf ht).normX Skew₃).size (φ - ψ) :=
  (D.regularLeaf ht).flux_remainder

end Curvature.Coulomb
