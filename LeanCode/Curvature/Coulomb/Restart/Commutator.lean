import Curvature.Coulomb.Restart.ActionSize
import Curvature.Elliptic.Gauge.Rotation
import Curvature.Elliptic.Gauge.Series

/-!
# Conjugation and its mean on one-forms of class `H¹`

For Lemma `st:coulomb-restart:remainder`. For `v` of class `X` with values in `so(3)` the
commutator `F ↦ Fv - vF` is a bounded operator on `H¹`. Its exponential series and the series with
coefficients `1/(n+1)!` act pointwise as `H ↦ e^{-v}He^v` and `H ↦ ∫₀¹ e^{-rv}He^{rv} dr`. Bounded
continuous functions with values in the operators on the components form a Banach algebra, whose
evaluations and whose action on `L²` preserve all power series.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold BoundedContinuousFunction RealInnerProductSpace
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Elliptic (H1 Form L2Field)
open Elliptic.Gauge (series Dominated expCoeff meanCoeff expCoeff_dominated meanCoeff_dominated
  series_transfer series_smooth adjoint adjoint_apply series_adjoint series_adjoint_mean)
open Einstein.Iteration (productL2 productL2_ae)

section Multipliers

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {c : ℕ → ℝ}

/-- The action of a bounded continuous family of operators on classes. -/
def multiplierL (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    (X →ᵇ (W →L[ℝ] W)) →L[ℝ] L2Field W →L[ℝ] L2Field W :=
  productL2 (ContinuousLinearMap.id ℝ (W →L[ℝ] W))

omit [FiniteDimensional ℝ W] in
theorem multiplierL_ae (a : X →ᵇ (W →L[ℝ] W)) (G : L2Field W) :
    ∀ᵐ x, multiplierL W a G x = a x (G x) :=
  productL2_ae (ContinuousLinearMap.id ℝ (W →L[ℝ] W)) a G

omit [FiniteDimensional ℝ W] in
theorem bounded_pow (a : X →ᵇ (W →L[ℝ] W)) (n : ℕ) (x : X) : (a ^ n) x = a x ^ n :=
  BoundedContinuousFunction.pow_apply n a x

omit [FiniteDimensional ℝ W] in
theorem multiplierL_pow (a : X →ᵇ (W →L[ℝ] W)) (n : ℕ) (G : L2Field W) :
    (multiplierL W a ^ n) G = multiplierL W (a ^ n) G := by
  induction n generalizing G with
  | zero =>
    refine Lp.ext ?_
    filter_upwards [multiplierL_ae (a ^ 0) G] with x hx
    rw [hx]
    rfl
  | succ n ih =>
    rw [pow_succ]
    refine (ih (multiplierL W a G)).trans (Lp.ext ?_)
    filter_upwards [multiplierL_ae (a ^ n) (multiplierL W a G), multiplierL_ae a G,
      multiplierL_ae (a ^ (n + 1)) G] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃, bounded_pow, bounded_pow, pow_succ]
    rfl

theorem bounded_series (hc : Dominated c) (a : X →ᵇ (W →L[ℝ] W)) (x : X) :
    series c a x = series c (a x) := by
  have h := series_transfer (T := a) (S := a x) hc (BoundedContinuousFunction.evalCLM ℝ x)
    (ContinuousLinearMap.id ℝ (W →L[ℝ] W)) fun n => bounded_pow a n x
  exact h

theorem multiplier_series (hc : Dominated c) (a : X →ᵇ (W →L[ℝ] W)) (G : L2Field W) :
    ∀ᵐ x, series c (multiplierL W a) G x = series c (a x) (G x) := by
  have h : series c (multiplierL W a) G = multiplierL W (series c a) G := by
    have h := series_transfer (T := multiplierL W a) (S := a) hc
      (ContinuousLinearMap.apply ℝ (L2Field W) G) ((multiplierL W).flip G)
        fun n => multiplierL_pow a n G
    exact h
  rw [h]
  filter_upwards [multiplierL_ae (series c a) G] with x hx
  rw [hx, bounded_series hc]

omit [FiniteDimensional ℝ W] in
theorem product_multiplier {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] W →L[ℝ] W) (f : X →ᵇ V) (G : L2Field W) :
    productL2 B f G = multiplierL W (B.compLeftContinuousBounded X f) G := by
  refine Lp.ext ?_
  filter_upwards [productL2_ae B f G, multiplierL_ae (B.compLeftContinuousBounded X f) G]
    with x h₁ h₂
  rw [h₁, h₂]
  rfl

/-- Power series of intertwined operators are intertwined. -/
theorem series_intertwine {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {c : ℕ → ℝ} (hc : Dominated c) (T : E →L[ℝ] E) (T' : G →L[ℝ] G) (L : E →L[ℝ] G)
    (h : ∀ F, L (T F) = T' (L F)) (F : E) : L (series c T F) = series c T' (L F) := by
  have hp (n : ℕ) (F : E) : L ((T ^ n) F) = (T' ^ n) (L F) := by
    induction n generalizing F with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact (ih (T F)).trans (congrArg _ (h F))
  have hs := series_transfer (T := T) (S := T') hc (L.comp (ContinuousLinearMap.apply ℝ E F))
    (ContinuousLinearMap.apply ℝ G (L F)) fun n => hp n F
  exact hs

/-- The values of a power series of an operator which acts pointwise on the values. -/
theorem series_value (hc : Dominated c) (T : H1 ℝ W →L[ℝ] H1 ℝ W) (a : X →ᵇ (W →L[ℝ] W))
    (h : ∀ F, valueH W (T F) = multiplierL W a (valueH W F)) (F : H1 ℝ W) :
    ∀ᵐ x, (series c T F).value x = series c (a x) (F.value x) := by
  rw [← valueH_apply, series_intertwine hc T (multiplierL W a) (valueH W) h]
  exact multiplier_series hc a F.value

end Multipliers

/-- Bilinear maps of inner product spaces. -/
abbrev Bilinear (V₁ V₂ V₃ : Type*) [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [NormedAddCommGroup V₃]
    [InnerProductSpace ℝ V₃] := V₁ →L[ℝ] V₂ →L[ℝ] V₃

section Operators

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

instance valuesComplete : CompleteSpace V := FiniteDimensional.complete ℝ V

instance classesComplete : CompleteSpace (H1 ℝ V) := inferInstance

instance operatorsComplete : CompleteSpace (H1 ℝ V →L[ℝ] H1 ℝ V) := inferInstance

instance operatorsRing : NormedRing (H1 ℝ V →L[ℝ] H1 ℝ V) := ContinuousLinearMap.toNormedRing

instance operatorsAlgebra : NormedAlgebra ℝ (H1 ℝ V →L[ℝ] H1 ℝ V) :=
  ContinuousLinearMap.toNormedAlgebra

variable (β : Bilinear V V V)

/-- The operators `Σ β(v,·)ⁿ/n!`. For the commutator these are `H ↦ e^{-v}He^v`. -/
def conjugation (v : Elliptic.X ℝ V) : H1 ℝ (Form V) →L[ℝ] H1 ℝ (Form V) :=
  series expCoeff (action β v)

/-- The operators `Σ β(v,·)ⁿ/(n+1)!`. For the commutator these are `H ↦ ∫₀¹ e^{-rv}He^{rv} dr`. -/
def average (v : Elliptic.X ℝ V) : H1 ℝ (Form V) →L[ℝ] H1 ℝ (Form V) :=
  series meanCoeff (action β v)

theorem conjugation_smooth : ContDiff ℝ ∞ (conjugation β) :=
  (series_smooth expCoeff_dominated).comp (action β).contDiff

theorem average_smooth : ContDiff ℝ ∞ (average β) :=
  (series_smooth meanCoeff_dominated).comp (action β).contDiff

variable {β} {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {ι : V →L[ℝ] A}
  (hι : ∀ z Y, ι (β z Y) = adjoint (ι z) (ι Y))

include hι

omit [FiniteDimensional ℝ V] in
theorem components_pow [FiniteDimensional ℝ V] (z : V) (n : ℕ) (F : Form V) (j : Fin 3) :
    ι (((formAct β z ^ n) F) j) = (adjoint (ι z) ^ n) (ι (F j)) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine (ih (formAct β z F)).trans (congrArg _ ?_)
    rw [formAct_apply, hι]
    rfl

/-- The series of the action on the components. -/
theorem components_series [CompleteSpace A] {c : ℕ → ℝ} (hc : Dominated c) (z : V) (F : Form V)
    (j : Fin 3) : ι (series c (formAct β z) F j) = series c (adjoint (ι z)) (ι (F j)) := by
  let p : (Form V →L[ℝ] Form V) →L[ℝ] A :=
    (ι.comp (PiLp.proj 2 (fun _ : Fin 3 => V) j)).comp (ContinuousLinearMap.apply ℝ (Form V) F)
  have h := series_transfer (T := formAct β z) (S := adjoint (ι z)) hc p
    (ContinuousLinearMap.apply ℝ A (ι (F j))) fun n => components_pow hι z n F j
  exact h

/-- The values of the series of the action. -/
theorem action_series [CompleteSpace A] {c : ℕ → ℝ} (hc : Dominated c) (v : Elliptic.X ℝ V)
    (F : H1 ℝ (Form V)) : ∀ᵐ x, ∀ j, ι ((series c (action β v) F).value x j) =
      series c (adjoint (ι (v.representative x))) (ι (F.value x j)) := by
  have h := series_value hc (action β v) ((formAct β).compLeftContinuousBounded X (boundedL V v))
    (fun F => (action_value β v F).trans (product_multiplier (formAct β) (boundedL V v) _)) F
  filter_upwards [h] with x hx j
  rw [hx]
  exact components_series hι hc (v.representative x) (F.value x) j

/-- The first operator acts pointwise by conjugation. -/
theorem conjugation_ae [CompleteSpace A] (v : Elliptic.X ℝ V) (F : H1 ℝ (Form V)) :
    ∀ᵐ x, ∀ j, ι ((conjugation β v F).value x j) =
      Elliptic.Gauge.C (ι (v.representative x)) (ι (F.value x j)) := by
  filter_upwards [action_series hι expCoeff_dominated v F] with x hx j
  rw [← series_adjoint]
  exact hx j

/-- The second operator acts pointwise by the mean value of the conjugations. -/
theorem average_ae [CompleteSpace A] (v : Elliptic.X ℝ V) (F : H1 ℝ (Form V)) :
    ∀ᵐ x, ∀ j, ι ((average β v F).value x j) =
      Elliptic.Gauge.M (ι (v.representative x)) (ι (F.value x j)) := by
  filter_upwards [action_series hι meanCoeff_dominated v F] with x hx j
  rw [← series_adjoint_mean]
  exact hx j

end Operators

section Bracket

/-- The negative commutator of matrices as a bilinear map. -/
def commutatorL : Mat₃ →L[ℝ] Mat₃ →L[ℝ] Mat₃ :=
  (ContinuousLinearMap.mul ℝ Mat₃).flip - ContinuousLinearMap.mul ℝ Mat₃

theorem commutator_skew {z Y : Mat₃} (hz : z ∈ Skew₃) (hY : Y ∈ Skew₃) :
    Y * z - z * Y ∈ Skew₃ := by
  change (Y * z - z * Y).transpose = -(Y * z - z * Y)
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    show z.transpose = -z from hz, show Y.transpose = -Y from hY]
  noncomm_ring

/-- The inclusion of `so(3)` into the matrices, as spaces with the Frobenius inner product. -/
def skewInclusion : Skew₃ →ₗᵢ[ℝ] Mat₃ := Skew₃.subtypeₗᵢ

theorem skewInclusion_apply (z : Skew₃) : skewInclusion z = (z : Mat₃) := rfl

/-- The negative commutator `(z,Y) ↦ Yz - zY` on `so(3)`. -/
def bracket : Bilinear Skew₃ Skew₃ Skew₃ :=
  (ContinuousLinearMap.compL ℝ Skew₃ Mat₃ Skew₃ Skew₃.orthogonalProjectionOnto).comp
    (commutatorL.bilinearComp skewInclusion.toContinuousLinearMap
      skewInclusion.toContinuousLinearMap)

theorem bracket_coe (z Y : Skew₃) : skewInclusion (bracket z Y) =
    adjoint (skewInclusion z) (skewInclusion Y) := by
  change ((Skew₃.orthogonalProjectionOnto (adjoint (z : Mat₃) (Y : Mat₃)) : Skew₃) : Mat₃) = _
  exact Submodule.starProjection_eq_self_iff.mpr (commutator_skew z.2 Y.2)

theorem bracket_le (z Y : Skew₃) : ‖bracket z Y‖ ≤ 2 * ‖z‖ * ‖Y‖ := by
  rw [← skewInclusion.norm_map (bracket z Y), bracket_coe, adjoint_apply]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  rw [skewInclusion.norm_map, skewInclusion.norm_map]
  exact le_of_eq (by ring)

end Bracket
end Curvature.Coulomb
