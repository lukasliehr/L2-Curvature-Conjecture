import Curvature.Coulomb.Data.ConnectionPaths
import Curvature.Coulomb.Restart.InverseOperator

/-!
# The rotational connection of a rotated frame

For Definition `st:x3-043:leaf-logarithm`. For an orthonormal frame `E` on a leaf and a smooth
rotation `O` the frame `e_b = ∑_a O^a_b E_a` is orthonormal with the connection
`O⁻¹ΓO + O⁻¹dO`. For a smooth connection with values in `𝔰𝔬(3)` a vanishing weak divergence is the
same as a vanishing covariant trace at every point.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Function
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Chart (christoffel)
open CoordinateDensity (matrix form density)
open Sobolev (axis)

local notation "I" => 𝓘(ℝ, X)
local notation "ξ" => OpenPartialHomeomorph.refl X

section Frames

/-- The frame `e_b = ∑_a O^a_b E_a`. -/
def rotatedFrame (E : Fin 3 → X → X) (O : X → Mat₃) (b : Fin 3) (x : X) : X :=
  ∑ a, O x a b • E a x

theorem frameArray_rotated (E : Fin 3 → X → X) (O : X → Mat₃) (x : X) :
    (frameArray fun b => rotatedFrame E O b x) = (frameArray fun b => E b x) * O x := by
  ext i b
  change (∑ a, O x a b • E a x : X).ofLp i = _
  rw [WithLp.ofLp_sum, Finset.sum_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

variable {g : BilinearField I X} (hg : IsRiemannian I g) {E : Fin 3 → X → X} {O : X → Mat₃}

theorem Frame.contDiff (h : Frame g E) (j : Fin 3) : ContDiff ℝ ∞ (E j) :=
  contDiffOn_univ.mp ((contMDiffOn_vectorSpace_iff_contDiffOn (V := E j)).mp (h.smooth j))

theorem Frame.gram_one (h : Frame g E) (x : X) :
    (frameArray fun b => E b x).transpose * matrix g x * (frameArray fun b => E b x) = 1 := by
  ext a b
  rw [form_frame, Matrix.one_apply]
  exact h.orthonormal x a b

theorem Frame.rotated (h : Frame g E) (hO : ContDiff ℝ ∞ O)
    (hr : ∀ x, (O x).transpose * O x = 1) : Frame g (rotatedFrame E O) where
  smooth j := by
    refine (contMDiffOn_vectorSpace_iff_contDiffOn (V := rotatedFrame E O j)).mpr
      (ContDiff.contDiffOn ?_)
    exact ContDiff.sum fun a _ => (smooth_matrix.mp hO a j).smul (h.contDiff a)
  orthonormal x a b := by
    have h₁ : (frameArray fun b => rotatedFrame E O b x).transpose * matrix g x *
        (frameArray fun b => rotatedFrame E O b x) = 1 := by
      rw [frameArray_rotated, Matrix.transpose_mul]
      calc _ = (O x).transpose * ((frameArray fun b => E b x).transpose * matrix g x *
            (frameArray fun b => E b x)) * O x := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h.gram_one, Matrix.mul_one, hr]
    have h₂ := congrFun (congrFun h₁ a) b
    rw [form_frame, Matrix.one_apply] at h₂
    exact h₂

/-- A one-form in the coordinates of its argument. -/
theorem oneForm_axes {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (U : MultilinearMap ℝ (fun _ : Fin 1 => X) V) (v : Fin 1 → X) :
    U v = ∑ p, v 0 p • U (tupleAxis fun _ : Fin 1 => p) := by
  have h := update_axes U v 0 (v 0)
  rw [update_eq_self] at h
  refine h.trans (Finset.sum_congr rfl fun p _ => congrArg (fun w => v 0 p • U w) ?_)
  funext j
  rw [Fin.fin_one_eq_zero j, update_self]
  rfl

include hg

theorem rotational_rotated_axis (h : Frame g E) (hO : ContDiff ℝ ∞ O)
    (hr : ∀ x, (O x).transpose * O x = 1) (x : X) (i : Fin 3) :
    rotational hg.toSmoothMetric (rotatedFrame E O) x (tupleAxis fun _ : Fin 1 => i) =
      (O x)⁻¹ * rotational hg.toSmoothMetric E x (tupleAxis fun _ : Fin 1 => i) * O x +
        (O x)⁻¹ * fderiv ℝ O x (axis i) := by
  have hM : ContDiff ℝ ∞ fun y => frameArray fun b => E b y := smooth_matrix.mpr fun p b =>
    (EuclideanSpace.proj p : X →L[ℝ] ℝ).contDiff.comp (h.contDiff b)
  have hd : fderiv ℝ (fun y => frameArray fun b => rotatedFrame E O b y) x (axis i) =
      (frameArray fun b => E b x) * fderiv ℝ O x (axis i) +
        fderiv ℝ (fun y => frameArray fun b => E b y) x (axis i) * O x := by
    have he : (fun y => frameArray fun b => rotatedFrame E O b y) =
        fun y => (frameArray fun b => E b y) * O y := funext fun y => frameArray_rotated E O y
    have h₁ := (hM.differentiable (by simp) x).hasFDerivAt.mul'
      (hO.differentiable (by simp) x).hasFDerivAt
    rw [he]
    exact DFunLike.congr_fun h₁.fderiv (axis i)
  rw [rotational_axis hg x (h.rotated hO hr).contDiff i, rotational_axis hg x h.contDiff i, hd,
    frameArray_rotated, Matrix.inv_eq_left_inv (hr x), Matrix.transpose_mul]
  have h₂ := h.gram_one x
  generalize (frameArray fun b => E b x) = M at h₂ ⊢
  generalize (frameArray fun q => christoffel (form g) x (axis i) (axis q)) = L
  generalize fderiv ℝ (fun y => frameArray fun b => E b y) x (axis i) = M'
  generalize fderiv ℝ O x (axis i) = O'
  have h₃ : M.transpose * (matrix g x * (M * O')) = O' := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h₂, Matrix.one_mul]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, h₃]
  abel

/-- The classical connection of the rotated frame is `O⁻¹ΓO + O⁻¹dO`. -/
theorem rotational_rotated (h : Frame g E) (hO : ContDiff ℝ ∞ O)
    (hr : ∀ x, (O x).transpose * O x = 1) (x : X) (v : Fin 1 → X) :
    rotational hg.toSmoothMetric (rotatedFrame E O) x v =
      (O x)⁻¹ * rotational hg.toSmoothMetric E x v * O x + (O x)⁻¹ * fderiv ℝ O x (v 0) := by
  have h₁ : fderiv ℝ O x (v 0) = ∑ p, v 0 p • fderiv ℝ O x (axis p) := by
    conv_lhs => rw [← sum_axis (v 0), map_sum]
    exact Finset.sum_congr rfl fun p _ => map_smul _ _ _
  refine (oneForm_axes (rotational hg.toSmoothMetric (rotatedFrame E O) x) v).trans ?_
  refine Eq.trans ?_ (congrArg₂ (fun A B : Mat₃ => (O x)⁻¹ * A * O x + (O x)⁻¹ * B)
    (oneForm_axes (rotational hg.toSmoothMetric E x) v) h₁).symm
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
  exact congrArg (v 0 p • ·) (rotational_rotated_axis hg h hO hr x p)

end Frames

section Divergence

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {g : BilinearField I X} (hg : IsRiemannian I g)
include hg

theorem traceForm_continuous {G : Field X V 2} (hG : Smooth G) : Continuous (traceForm hg G) := by
  have he : traceForm hg G = fun y => ∑ a, ∑ b, (matrix g y)⁻¹ a b • entry ξ G ![a,b] y :=
    funext (traceForm_refl hg G)
  have hi (a b : Fin 3) : Continuous fun y => (matrix g y)⁻¹ a b := by
    have h₁ : (fun y => (matrix g y)⁻¹ a b) = fun y => (density g y)⁻¹ * flux g y a b := by
      funext y
      rw [flux_entry, ← mul_assoc, inv_mul_cancel₀ (density_positive hg y).ne', one_mul]
    rw [h₁]
    exact ((density_continuous hg).inv₀ fun y => (density_positive hg y).ne').mul
      (flux_smooth hg a b).continuous
  rw [he]
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => (hi a b).smul ?_
  exact (contDiffOn_univ.mp (hG.entries refl_chart ![a,b])).continuous

/-- For a smooth one-form a vanishing weak divergence is a vanishing covariant trace. -/
theorem divergence_trace_iff [FiniteDimensional ℝ V] {F : Field X V 1} (hF : Smooth F) :
    (∀ w : Tests X V, divergence hg F w = 0) ↔
      ∀ x, traceForm hg (cov hg.toSmoothMetric F) x = 0 := by
  obtain ⟨h₁, h₂⟩ := hasDivergence_trace hg (hF.weak hg.toSmoothMetric)
  constructor
  · intro h
    have h₃ := divergence_zero hg h₁ h₂ h
    exact congrFun ((traceForm_continuous hg (hF.derivative hg.toSmoothMetric)).ae_eq_iff_eq volume
      continuous_const |>.mp h₃)
  · intro h w
    rw [h₂ w]
    simp only [h, inner_zero_left, integral_zero]

/-- The tests with values in `𝔰𝔬(3)` suffice for a smooth one-form with values in `𝔰𝔬(3)`. -/
theorem skew_divergence_iff {F : Field X Mat₃ 1} (hF : Smooth F) (hs : ∀ x v, F x v ∈ Skew₃) :
    (∀ w : Tests X Skew₃, divergence hg (skewValues F) w = 0) ↔
      ∀ w : Tests X Mat₃, divergence hg F w = 0 := by
  have h₁ : Smooth (skewValues F) := hF.mapValues Skew₃.orthogonalProjectionOnto
  have h₂ : mapValues Skew₃.subtypeL (skewValues F) = F := by
    funext x
    refine MultilinearMap.ext fun v => ?_
    exact skewValues_coe hs x v
  have h₃ (x : X) : traceForm hg (cov hg.toSmoothMetric F) x =
      ((traceForm hg (cov hg.toSmoothMetric (skewValues F)) x : Skew₃) : Mat₃) := by
    have h₄ : cov hg.toSmoothMetric F =
        mapValues Skew₃.subtypeL (cov hg.toSmoothMetric (skewValues F)) := by
      rw [← cov_mapValues _ h₁, h₂]
    rw [h₄]
    exact traceForm_mapValues hg _ _ x
  rw [divergence_trace_iff hg h₁, divergence_trace_iff hg hF]
  refine forall_congr' fun x => ?_
  rw [h₃]
  exact (Submodule.coe_eq_zero).symm

end Divergence
end Curvature.Coulomb
