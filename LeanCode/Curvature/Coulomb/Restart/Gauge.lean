import Curvature.Coulomb.Restart.ConnectionClass

/-!
# The intrinsic Coulomb gauge

Theorem `st:coulomb-restart:theorem`. On a leaf with the constants `C_S, K` let the external
rotational connection satisfy `‖Γ‖ ≤ η ≤ η₁(C_S,K)`. There is exactly one `φ` in the closed
ball of radius `r₁` of `X_g(𝔰𝔬(3))` with `φ = -R_g(Γ + B_Γ(φ))`. The rotation `O = e^φ` gives the
weakly divergence-free connection `A = O⁻¹ΓO + O⁻¹dO` with `‖A‖ + ‖φ‖ ≤ C₁η`, and `O → I` at
infinity.
-/

open Filter MeasureTheory Set Manifold IsManifold NormedSpace
open scoped ENNReal ContDiff Topology Manifold BoundedContinuousFunction RealInnerProductSpace
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Elliptic (H1 Form L2Field)

/-- The rotation `e^{φ(x)}` of the continuous representative. -/
def gaugeRotation (φ : SkewX) (x : X) : Mat₃ := exp (φ.representative x : Mat₃)

/-- The conclusions of the intrinsic theorem for a logarithm `φ` and the connection class `Γ` on
a leaf, with a bound `η` of the norm of `Γ`. -/
structure IsGauge {C_S K : ℝ} (S : RegularLeaf C_S K) (Γ : SkewH) (η : ℝ) (φ : SkewX) :
    Prop where
  /-- `φ` lies in the closed ball of radius `r₁`. -/
  mem : (S.normX Skew₃).size φ ≤ gaugeRadius C_S K
  /-- `φ = -R_g(Γ + B_Γ(φ))`. -/
  fixed : φ = -(S.inverse Skew₃ (Γ + skewRemainder Γ φ))
  /-- `A = O⁻¹ΓO + O⁻¹dO` with the weak differential of `O = e^φ` is of class `H¹_ext`, has
  vanishing weak divergence and satisfies `‖A‖ + ‖φ‖ ≤ C₁η`. -/
  connection : ∃ (A : SkewH) (dO : L2Field (Form Mat₃)),
    WeakCov S.g (function (gaugeRotation φ)) (fieldOne dO) ∧
    (∀ᵐ x, ∀ j, (A.value x j : Mat₃) =
      (gaugeRotation φ x)⁻¹ * (Γ.value x j : Mat₃) * gaugeRotation φ x +
        (gaugeRotation φ x)⁻¹ * dO x j) ∧
    (∀ w : Tests X Skew₃, divergence S.riem (fieldOne A.value) w = 0) ∧
    (S.normH Skew₃).size A + (S.normX Skew₃).size φ ≤ gaugeConstant C_S K * η
  /-- `O(x) ∈ SO(3)`. -/
  rotation : ∀ x, gaugeRotation φ x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ
  /-- `O(x) → I` at infinity. -/
  infinity : Tendsto (gaugeRotation φ) (cocompact X) (𝓝 1)
  /-- `‖φ‖ ≤ 2C_Rη` and `‖φ‖ ≤ (2/3)r₁ < r₁`. -/
  size_le : (S.normX Skew₃).size φ ≤ 2 * inverseConstant C_S K * η ∧
    (S.normX Skew₃).size φ ≤ 2 / 3 * gaugeRadius C_S K ∧
      (S.normX Skew₃).size φ < gaugeRadius C_S K
  /-- The continuous representative, which is bounded by `C_∞r₁ ≤ 1/60`. -/
  continuous : Continuous φ.representative ∧ φ.representative =ᵐ[volume] φ.value ∧
    ∀ x, ‖φ.representative x‖ ≤ supConstant C_S * gaugeRadius C_S K
  /-- If `div_g Γ = 0`, then `φ = 0`. -/
  zero : (∀ w : Tests X Skew₃, divergence S.riem (fieldOne Γ.value) w = 0) → φ = 0

theorem class_sum {W : Type*} [NormedAddCommGroup W] {u v w : L2Field W} (h : u = v + w) :
    ∀ᵐ x, u x = v x + w x := by
  rw [h]
  exact Lp.coeFn_add v w

theorem gaugeRotation_inv (φ : SkewX) (x : X) :
    (gaugeRotation φ x)⁻¹ = exp (-(φ.representative x : Mat₃)) :=
  (Matrix.exp_neg _).symm

theorem gaugeRotation_mem (φ : SkewX) (x : X) :
    gaugeRotation φ x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Elliptic.Gauge.exp_rotation (φ.representative x).property

namespace RegularLeaf

variable {C_S K : ℝ} (S : RegularLeaf C_S K) (hC : 1 ≤ C_S)

include hC

theorem isGauge {Γ : SkewH} {η : ℝ} (hη : (S.normH Skew₃).size Γ ≤ η)
    (hη₁ : η ≤ gaugeThreshold C_S K) {φ : SkewX}
    (hφ : (S.normX Skew₃).size φ ≤ gaugeRadius C_S K) (h : φ = S.gaugeMap Γ φ) :
    IsGauge S Γ η φ where
  mem := hφ
  fixed := h
  connection := by
    refine ⟨gaugedClass φ Γ, rotationGradient φ, rotation_weak S.toCoordinateLeaf φ, ?_,
      (S.gaugeMap_iff Γ φ).mp h, ?_⟩
    · filter_upwards [skewFlux_identity φ Γ, class_sum (gaugedClass_value φ Γ)] with x h₁ h₂ j
      rw [gaugeRotation_inv, h₂]
      exact (h₁ j).symm
    · have e : gaugedClass φ Γ = dX Skew₃ φ + (Γ + skewRemainder Γ φ) :=
        congrArg (fun F : SkewH => dX Skew₃ φ + F) (add_skewRemainder Γ φ).symm
      have h₁ := (S.gauge_contraction hC).total_le (D := (dX Skew₃).toContinuousLinearMap)
        S.normX_dX hη hη₁ hφ h
      exact (congrArg (fun F : SkewH => (S.normH Skew₃).size F + (S.normX Skew₃).size φ) e).trans_le
        h₁
  rotation := gaugeRotation_mem φ
  infinity := rotation_infinity φ
  size_le := (S.gauge_contraction hC).solution_le hη hη₁ hφ h
  continuous := ⟨φ.continuous_representative, φ.representative_ae, fun x =>
    (S.sup_bound φ x).trans (mul_le_mul_of_nonneg_left hφ (supConstant_nonneg S.sobolev.1))⟩
  zero hd := (S.gauge_contraction hC).solution_zero (hη.trans hη₁) (S.inverse_zero hd) hφ h

/-- Theorem `st:coulomb-restart:theorem` on a leaf, for a connection given by its class. -/
theorem coulomb_gauge {Γ : SkewH} {η : ℝ} (hη : (S.normH Skew₃).size Γ ≤ η)
    (hη₁ : η ≤ gaugeThreshold C_S K) :
    (∃! φ : SkewX, (S.normX Skew₃).size φ ≤ gaugeRadius C_S K ∧
      φ = -(S.inverse Skew₃ (Γ + skewRemainder Γ φ))) ∧
    (∀ φ : SkewX, (S.normX Skew₃).size φ ≤ gaugeRadius C_S K →
      φ = -(S.inverse Skew₃ (Γ + skewRemainder Γ φ)) → IsGauge S Γ η φ) ∧
    supConstant C_S * gaugeRadius C_S K ≤ 1 / 60 ∧
    ∀ v w : SkewX, (S.normX Skew₃).size v ≤ gaugeRadius C_S K →
      (S.normX Skew₃).size w ≤ gaugeRadius C_S K →
        (S.normX Skew₃).size (-(S.inverse Skew₃ (Γ + skewRemainder Γ v)) -
          -(S.inverse Skew₃ (Γ + skewRemainder Γ w))) ≤ 3 / 8 * (S.normX Skew₃).size (v - w) :=
  ⟨(S.gauge_contraction hC).exists_unique (hη.trans hη₁),
    fun _ hφ h => S.isGauge hC hη hη₁ hφ h, sup_radius hC,
    fun _ _ hv hw => (S.gauge_contraction hC).map_lipschitz (hη.trans hη₁) hv hw⟩

end RegularLeaf

/-- Theorem `st:coulomb-restart:theorem` for the external rotational connection on the leaves of
a window, in particular of a singleton window. -/
theorem WindowData.coulomb_gauge {a b C_S K C_A t η : ℝ} (D : WindowData a b C_S K C_A)
    (ht : t ∈ Icc a b)
    (hη : size (D.riemannian ht) 2 (D.connection t) +
      size (D.riemannian ht) 2 (cov (D.riemannian ht).toSmoothMetric (D.connection t)) ≤ η)
    (hη₁ : η ≤ gaugeThreshold C_S K) :
    (∀ᵐ x, ∀ j, ((D.connectionClass t).value x j : Mat₃) = components (D.connection t) x j) ∧
    (∃! φ : SkewX, ((D.leaf ht).normX Skew₃).size φ ≤ gaugeRadius C_S K ∧
      φ = -((D.regularLeaf ht).inverse Skew₃
        (D.connectionClass t + skewRemainder (D.connectionClass t) φ))) ∧
    (∀ φ : SkewX, ((D.leaf ht).normX Skew₃).size φ ≤ gaugeRadius C_S K →
      φ = -((D.regularLeaf ht).inverse Skew₃
        (D.connectionClass t + skewRemainder (D.connectionClass t) φ)) →
        IsGauge (D.regularLeaf ht) (D.connectionClass t) η φ) ∧
    supConstant C_S * gaugeRadius C_S K ≤ 1 / 60 ∧
    ∀ v w : SkewX, ((D.leaf ht).normX Skew₃).size v ≤ gaugeRadius C_S K →
      ((D.leaf ht).normX Skew₃).size w ≤ gaugeRadius C_S K →
        ((D.leaf ht).normX Skew₃).size
          (-((D.regularLeaf ht).inverse Skew₃
              (D.connectionClass t + skewRemainder (D.connectionClass t) v)) -
            -((D.regularLeaf ht).inverse Skew₃
              (D.connectionClass t + skewRemainder (D.connectionClass t) w))) ≤
          3 / 8 * ((D.leaf ht).normX Skew₃).size (v - w) :=
  ⟨D.connectionClass_ae ht, (D.regularLeaf ht).coulomb_gauge D.one_le_S
    ((D.connectionClass_size ht).trans_le hη) hη₁⟩

end Curvature.Coulomb
