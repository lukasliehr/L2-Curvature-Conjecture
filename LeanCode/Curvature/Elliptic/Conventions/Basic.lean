import Curvature.Elliptic.Background
import Curvature.Sobolev.Homogeneous
import Curvature.Sobolev.VectorDistribution
import Curvature.Sobolev.CompletedTests
import Curvature.Weighted.WeakCalculus.Partial
import Mathlib.LinearAlgebra.Matrix.RowCol

/-!
# Elliptic conventions

Definition 7.9 (`st:elliptic:conventions`). All fields live on Euclidean
three-space. Arrays use Hilbert sums and a second derivative keeps both
ordered slots. The Laplacian uses the diagonal, with positive sign.
-/

noncomputable section

open MeasureTheory Filter Set TopologicalSpace FourierTransform
open scoped ENNReal ContDiff Topology Distributions Real Matrix.Norms.Frobenius

namespace Curvature.Elliptic

open Sobolev

abbrev Point := Domain 3
abbrev Region := Opens Point
abbrev Index := Fin 3
abbrev Form (V : Type*) [NormedAddCommGroup V] := Gradient 3 V
abbrev Hessian (V : Type*) [NormedAddCommGroup V] := Form (Form V)
abbrev Field (V : Type*) := Point → V
abbrev L2Field (V : Type*) [NormedAddCommGroup V] := L2Class 3 V
abbrev L6Field (V : Type*) [NormedAddCommGroup V] := Homogeneous.L6 V
abbrev Mat := Matrix Index Index ℝ
abbrev Test (U : Region) := 𝓓(U, ℝ)
abbrev vol (U : Region) : Measure Point := volume.restrict (U : Set Point)

@[simp] theorem vol_top : vol ⊤ = volume := by simp [vol]

abbrev S := S₃

def C_X : ℝ := π ^ (-1 / 2 : ℝ) + (2 * π ^ (3 / 2 : ℝ))⁻¹

def C_I : ℝ := max 1 S

theorem C_X_pos : 0 < C_X := by unfold C_X; positivity

theorem C_I_ge_one : 1 ≤ C_I := le_max_left _ _

theorem S_le_C_I : S ≤ C_I := le_max_right _ _

section Matrices
variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_product (A B : Matrix ι ι 𝕜) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  Matrix.frobenius_norm_mul _ _

theorem matrix_apply_bound (A : Matrix ι ι 𝕜) (v : EuclideanSpace 𝕜 ι) :
    ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
  have h := Matrix.frobenius_norm_mul A (Matrix.replicateCol Unit v.ofLp)
  rw [← Matrix.replicateCol_mulVec, Matrix.frobenius_norm_replicateCol,
    Matrix.frobenius_norm_replicateCol] at h
  exact h

theorem matrix_operator_bound (A : Matrix ι ι 𝕜) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (matrix_apply_bound A)

end Matrices

variable {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]

theorem form_sq (v : Form V) : ‖v‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 := gradient_norm_sq v

theorem hessian_sq (v : Hessian V) : ‖v‖ ^ 2 = ∑ j, ∑ k, ‖v j k‖ ^ 2 := by
  rw [form_sq]
  exact Finset.sum_congr rfl fun _ _ ↦ form_sq _

theorem form_l2_sq (v : Field (Form V)) (hv : MemLp v 2) :
    (eLpNorm v 2 volume).toReal ^ 2 = ∑ i, (eLpNorm (fun x ↦ v x i) 2 volume).toReal ^ 2 :=
  eLpNorm_gradient_sq hv

theorem hessian_l2_sq (v : Field (Hessian V)) (hv : MemLp v 2) :
    (eLpNorm v 2 volume).toReal ^ 2 =
      ∑ i, ∑ j, (eLpNorm (fun x ↦ v x i j) 2 volume).toReal ^ 2 := by
  rw [form_l2_sq v hv]
  exact Finset.sum_congr rfl fun i _ ↦ form_l2_sq _ (hv.eval_piLp i)

def laplacian (H : Field (Hessian V)) (x : Point) := ∑ i, H x i i

variable [NormedSpace ℝ V] [NormedSpace ℝ W]
    {U : Region} {f g : Field V} {G : Field (Form V)} {H : Field (Hessian V)}

abbrev Partial (U : Region) (i : Index) (f g : Field V) :=
  HasWeakDeriv volume U [axis i] f g

abbrev WeakGradient (U : Region) (f : Field V) (G : Field (Form V)) :=
  HasWeakGradient U f G

def WeakHessian (U : Region) (f : Field V) (H : Field (Hessian V)) : Prop :=
  ∀ i j, HasWeakDeriv volume U [axis i, axis j] f (fun x ↦ H x i j)

theorem partial_equation {i : Index} (h : Partial U i f g) (φ : Test U) :
    (∫ x, φ x • g x ∂vol U) = -(∫ x, testD [axis i] φ x • f x ∂vol U) := by
  rw [vol, test_integral_eq, test_integral_eq, h.equation]
  simp

theorem partial_unique [CompleteSpace V] {i : Index} {v : Field V} (h : Partial U i f g)
    (h' : Partial U i f v) : g =ᵐ[vol U] v := h.unique h'

theorem partial_linear [CompleteSpace V] [CompleteSpace W] {i : Index}
    (h : Partial U i f g) (T : V →L[ℝ] W) : Partial U i (T ∘ f) (T ∘ g) := h.postcomp T

theorem ordered_equation {vs : List Point} (h : HasWeakDeriv volume U vs f g) (φ : Test U) :
    (∫ x, φ x • g x ∂vol U) = ((-1 : ℝ) ^ vs.length) •
      ∫ x, testD vs φ x • f x ∂vol U := by
  rw [vol, test_integral_eq, test_integral_eq, h.equation]

theorem ordered_unique [CompleteSpace V] {vs ws : List Point} {v : Field V}
    (h : HasWeakDeriv volume U vs f g) (h' : HasWeakDeriv volume U ws f v)
    (hp : vs.Perm ws) : g =ᵐ[vol U] v := (h.perm hp).unique h'

theorem test_completion (hf : LocallyIntegrableOn f U volume) (φ : Test U) :
    (∫ x, φ x • f x ∂vol U) =
      ∫ x : NullMeasurableSpace Point (vol U), φ x • f x ∂(vol U).completion :=
  integral_eq_completion ((integrable_test_smul hf φ).mono_measure Measure.restrict_le_self)

theorem weak_hessian_iff (h : WeakGradient U f G) :
    WeakHessian U f H ↔ ∀ i j, Partial U i (fun x ↦ G x j) (fun x ↦ H x i j) := by
  constructor
  · intro hh i j
    exact (h.2 j).of_append ((hh i j).perm (List.Perm.swap _ _ []))
  · intro hh i j
    exact ((h.2 j).append (hh i j)).perm (List.Perm.swap _ _ [])

theorem weak_hessian_eq [CompleteSpace V] (h : WeakGradient U f G)
    (hl : LocallyIntegrableOn G U) (hh : LocallyIntegrableOn H U) :
    WeakHessian U f H ↔ WeakGradient U G H := by
  rw [weak_hessian_iff h]
  constructor
  · intro hd
    refine ⟨hl,fun i ↦ ?_⟩
    let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Index ↦ Form V) i
    have hi : LocallyIntegrableOn (fun x ↦ H x i) U :=
      L.locallyIntegrableOn_comp hh
    refine ⟨hl,hi,fun φ ↦ ?_⟩
    ext j
    let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Index ↦ V) j
    change P (∫ x, φ x • H x i) = P (((-1:ℝ) ^ [axis i].length) • ∫ x, testD [axis i] φ x • G x)
    rw [← P.integral_comp_comm (integrable_test_smul hi φ), map_smul,
      ← P.integral_comp_comm (integrable_test_smul hl _)]
    simp_rw [map_smul]
    exact (hd i j).equation φ
  · intro hd i j
    exact (hd.2 i).postcomp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Index ↦ V) j)

end Curvature.Elliptic
