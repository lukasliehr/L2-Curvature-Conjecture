import Curvature.Coulomb.InitialFrame.Classes

/-!
# Regularity of the initial Coulomb frame

For Corollary `st:coulomb:initial`. The differential of the exponential at a skew matrix integrates
orthogonal conjugates and is followed by an orthogonal multiplication, so `|DO| ≤ |Dφ|` pointwise
for `O = exp φ`. The logarithm is in every `C_b^m`, hence so are `O` and `d exp_φ`, and
`D f₀ = (DE) O + E d exp_φ[Dφ]` is in every `H^m(dx)`. The matrix of `f₀ = EO` has a positive
determinant.
-/

open Filter MeasureTheory Module Set Manifold IsManifold NormedSpace
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.InitialFrame

open CoordinateDensity (matrix)
open Harmonic (X)
open Sobolev (axis classicalGradient)
open Window (BoundedPath SobolevPath boundedPath_const sobolevPath_const product)
open Shift (sobolevPath_gradient)
open Canonical (AllBounded AllSobolev columns)

/-! ### Compositions and products -/

section General

variable {U V W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem component_path {f : X → V} (h : AllSobolev (classicalGradient f)) (m : ℕ) (i : Fin 3) :
    SobolevPath (0:ℝ) 0 ⊤ m fun _ x => fderiv ℝ f x (axis i) :=
  (sobolevPath_const (k := ⊤) (h m) 0 0).linear (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => V) i)

/-- A smooth function of a map in every `C_b^m` with gradient in every `H^m` has the same
properties. -/
theorem composition {P : U → V} (hP : ContDiff ℝ ∞ P) {f : X → U} (hf : ContDiff ℝ ∞ f)
    (hb : AllBounded f) (hD : AllSobolev (classicalGradient f)) :
    AllBounded (fun x => P (f x)) ∧ AllSobolev (classicalGradient fun x => P (f x)) := by
  refine ⟨fun m => ?_, fun m => ?_⟩
  · obtain ⟨F, -, hF⟩ := (boundedPath_const (k := ⊤) (hb m) (0:ℝ) 0).comp hP
    exact ⟨F 0, hF 0 (left_mem_Icc.mpr le_rfl)⟩
  · have h₁ : SobolevPath (0:ℝ) 0 ⊤ m fun _ => classicalGradient fun x => P (f x) := by
      refine sobolevPath_gradient fun i => ?_
      have h₂ := SobolevPath.apply₂ (ContinuousLinearMap.id ℝ (U →L[ℝ] V))
        ((boundedPath_const (k := ⊤) (hb m) (0:ℝ) 0).comp (hP.fderiv_right (m := ∞) (by simp)))
        (component_path hD m i)
      refine h₂.congr fun t _ => funext fun x => ?_
      exact DFunLike.congr_fun ((hP.differentiable (by simp) (f x)).hasFDerivAt.comp x
        (hf.differentiable (by simp) x).hasFDerivAt).fderiv (axis i)
    obtain ⟨F, -, hF⟩ := h₁
    exact ⟨F 0, hF 0 (left_mem_Icc.mpr le_rfl)⟩

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem fderiv_bilinear (T : U →L[ℝ] V →L[ℝ] W) {f : X → U} {q : X → V} (hf : ContDiff ℝ ∞ f)
    (hq : ContDiff ℝ ∞ q) (x u : X) : fderiv ℝ (fun y => T (f y) (q y)) x u =
      T (fderiv ℝ f x u) (q x) + T (f x) (fderiv ℝ q x u) := by
  have h₁ := T.hasFDerivAt_of_bilinear (hf.differentiable (by simp) x).hasFDerivAt
    (hq.differentiable (by simp) x).hasFDerivAt
  exact (DFunLike.congr_fun h₁.fderiv u).trans (add_comm _ _)

/-- A bilinear product of maps in every `C_b^m` with gradients in every `H^m`. -/
theorem bilinear_product (T : U →L[ℝ] V →L[ℝ] W) {f : X → U} {q : X → V} (hf : ContDiff ℝ ∞ f)
    (hq : ContDiff ℝ ∞ q) (hbf : AllBounded f) (hbq : AllBounded q)
    (hDf : AllSobolev (classicalGradient f)) (hDq : AllSobolev (classicalGradient q)) :
    AllBounded (fun x => T (f x) (q x)) ∧
      AllSobolev (classicalGradient fun x => T (f x) (q x)) := by
  refine ⟨fun m => ?_, fun m => ?_⟩
  · obtain ⟨F, -, hF⟩ := BoundedPath.apply₂ T (boundedPath_const (k := ⊤) (hbf m) (0:ℝ) 0)
      (boundedPath_const (k := ⊤) (hbq m) (0:ℝ) 0)
    exact ⟨F 0, hF 0 (left_mem_Icc.mpr le_rfl)⟩
  · have h₁ : SobolevPath (0:ℝ) 0 ⊤ m fun _ => classicalGradient fun x => T (f x) (q x) := by
      refine sobolevPath_gradient fun i => ?_
      have h₂ := SobolevPath.apply₂ T.flip (boundedPath_const (k := ⊤) (hbq m) (0:ℝ) 0)
        (component_path hDf m i)
      have h₃ := SobolevPath.apply₂ T (boundedPath_const (k := ⊤) (hbf m) (0:ℝ) 0)
        (component_path hDq m i)
      exact (h₂.add h₃).congr fun t _ => funext fun x => fderiv_bilinear T hf hq x (axis i)
    obtain ⟨F, -, hF⟩ := h₁
    exact ⟨F 0, hF 0 (left_mem_Icc.mpr le_rfl)⟩

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem gradient_bilinear_le (T : U →L[ℝ] V →L[ℝ] W) (hT : ∀ u v, ‖T u v‖ ≤ ‖u‖ * ‖v‖) {f : X → U}
    {q : X → V} (hf : ContDiff ℝ ∞ f) (hq : ContDiff ℝ ∞ q) (x : X) :
    ‖classicalGradient (fun y => T (f y) (q y)) x‖ ≤
      3 * (‖classicalGradient f x‖ * ‖q x‖ + ‖f x‖ * ‖classicalGradient q x‖) := by
  refine Canonical.gradient_le fun i => ?_
  rw [fderiv_bilinear T hf hq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (hT _ _).trans
      (mul_le_mul_of_nonneg_right (Canonical.component_le f x i) (norm_nonneg _))
  · exact (hT _ _).trans
      (mul_le_mul_of_nonneg_left (Canonical.component_le q x i) (norm_nonneg _))

end General

theorem gradient_product_le {P Q : X → Mat₃} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (x : X) :
    ‖classicalGradient (fun y => P y * Q y) x‖ ≤
      3 * (‖classicalGradient P x‖ * ‖Q x‖ + ‖P x‖ * ‖classicalGradient Q x‖) :=
  gradient_bilinear_le product Matrix.frobenius_norm_mul hP hQ x

/-! ### Orthogonal invariance of the Frobenius norm -/

theorem norm_sq_trace (M : Mat₃) : ‖M‖ ^ 2 = (M.transpose * M).trace := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner, Finset.sum_comm]
  rfl

theorem norm_rotation_mul {O : Mat₃} (hO : O.transpose * O = 1) (M : Mat₃) : ‖O * M‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_trace, norm_sq_trace, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc O.transpose, hO, Matrix.one_mul]

theorem norm_mul_rotation {O : Mat₃} (hO : O.transpose * O = 1) (M : Mat₃) : ‖M * O‖ = ‖M‖ := by
  rw [← Matrix.frobenius_norm_transpose, Matrix.transpose_mul, norm_rotation_mul,
    Matrix.frobenius_norm_transpose]
  rw [Matrix.transpose_transpose]
  exact mul_eq_one_comm.mp hO

/-- The exponential differential at a skew matrix does not increase the Frobenius norm. -/
theorem exponential_le {z : Mat₃} (hz : z ∈ Skew₃) (Y : Mat₃) : ‖fderiv ℝ exp z Y‖ ≤ ‖Y‖ := by
  have ho {w : Mat₃} (hw : w ∈ Skew₃) : (exp w).transpose * exp w = 1 :=
    (mem_rotation₃.mp (Elliptic.Gauge.exp_rotation hw)).1
  refine (congrArg norm (Elliptic.Gauge.fderiv_exponential z Y)).trans_le ?_
  refine ((norm_rotation_mul (ho hz) _).trans
    (congrArg norm (Elliptic.Gauge.matrix_M_apply z Y))).trans_le ?_
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖Y‖) fun s _ => ?_).trans_eq
    (by simp)
  have hs := Skew₃.smul_mem s hz
  rw [norm_mul_rotation (ho hs), norm_rotation_mul (ho (Skew₃.neg_mem hs))]

/-! ### The rotation -/

variable {φ : SkewX}

/-- The derivative of `O = exp φ`. -/
theorem fderiv_rotation (h : ContDiff ℝ ∞ φ.representative) (x u : X) :
    fderiv ℝ (gaugeRotation φ) x u =
      fderiv ℝ exp (φ.representative x : Mat₃) (fderiv ℝ φ.representative x u : Skew₃) := by
  have h₁ := (Skew₃.subtypeL.hasFDerivAt (x := φ.representative x)).comp x
    (h.differentiable (by simp) x).hasFDerivAt
  have h₂ := ((Elliptic.Gauge.exp_smooth (A := Mat₃)).differentiable (by simp)
    (φ.representative x : Mat₃)).hasFDerivAt
  exact DFunLike.congr_fun (h₂.comp x h₁).fderiv u

/-- `|DO| ≤ |Dφ|` pointwise. -/
theorem gradient_rotation (h : ContDiff ℝ ∞ φ.representative) (x : X) :
    ‖classicalGradient (gaugeRotation φ) x‖ ≤ ‖classicalGradient φ.representative x‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  exact (congrArg norm (fderiv_rotation h x (axis i))).trans_le
    (exponential_le (φ.representative x).property _)

theorem norm_rotation (φ : SkewX) (x : X) : ‖gaugeRotation φ x‖ ≤ 2 := by
  have h₁ := norm_sq_trace (gaugeRotation φ x)
  rw [gaugeRotation_orthogonal, Matrix.trace_one, Fintype.card_fin] at h₁
  push_cast at h₁
  nlinarith [norm_nonneg (gaugeRotation φ x)]

/-- The rotation of a logarithm in every `C_b^m` with `Dφ` in every `H^m(dx)`. -/
theorem rotation_regular (hs : ContDiff ℝ ∞ φ.representative) (h : AllBounded φ.representative)
    (hD : AllSobolev (classicalGradient φ.representative)) :
    AllBounded (gaugeRotation φ) ∧ AllSobolev (classicalGradient (gaugeRotation φ)) :=
  composition (P := fun z : Skew₃ => exp (z : Mat₃))
    ((Elliptic.Gauge.exp_smooth (A := Mat₃)).comp Skew₃.subtypeL.contDiff) hs h hD

/-! ### The frame -/

variable {g : BilinearField 𝓘(ℝ, X) X} {k : Field X ℝ 2}

namespace SmallDatum

variable (h : SmallDatum g k)
include h

theorem columns_array_smooth : ContDiff ℝ ∞ fun x => frameArray fun j => columns g j x :=
  Canonical.root_matrix_smooth h.riemannian h.band

/-- The rotation is in every `C_b^m` and its gradient is in every `H^m(dx)`. -/
theorem rotation_classes :
    AllBounded (rotation g) ∧ AllSobolev (classicalGradient (rotation g)) :=
  rotation_regular h.logarithm_smooth h.logarithm_bounded h.logarithm_sobolev

omit h in
theorem array_product : (fun x => frameArray fun j => initialFrame g j x) =
    fun x => product (frameArray fun j => columns g j x) (rotation g x) :=
  funext frameArray_initial

/-- The matrix of the initial frame is smooth. -/
theorem array_smooth : ContDiff ℝ ∞ fun x => frameArray fun j => initialFrame g j x := by
  rw [array_product]
  exact product.isBoundedBilinearMap.contDiff.comp
    (h.columns_array_smooth.prodMk h.rotation_smooth)

/-- The matrix of the initial frame has a positive determinant. -/
theorem determinant_pos (x : X) : 0 < (frameArray fun j => initialFrame g j x).det := by
  have h₁ : (rotation g x).det = 1 := (mem_rotation₃.mp (gaugeRotation_mem (logarithm g) x)).2
  rw [frameArray_initial, Matrix.det_mul, h₁, mul_one]
  exact (h.canonical.1.1 x).1.det_pos

/-- The matrix of the initial frame is in every `C_b^m` and its gradient is in every
`H^m(dx)`. -/
theorem array_classes : AllBounded (fun x => frameArray fun j => initialFrame g j x) ∧
    AllSobolev (classicalGradient fun x => frameArray fun j => initialFrame g j x) := by
  rw [array_product]
  exact bilinear_product product h.columns_array_smooth h.rotation_smooth
    h.canonical.1.2.2.2.1 h.rotation_classes.1 h.canonical.1.2.2.2.2.1 h.rotation_classes.2

end SmallDatum
end Curvature.Coulomb.InitialFrame
