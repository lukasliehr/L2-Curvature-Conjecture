import Curvature.LowReference.Development.Basic
import Curvature.Strategy.Provisional.Orientation

/-!
# The canonical frame and its orientation

Definition `st:low-reference:development`, the remarks on the initial frame. The reversed input has
the same metric and the opposite second form, so its canonical frame is the same ordered triple. The
determinant of the canonical frame in the labels is positive. In a selected product the determinant
of the spatial frame does not vanish and is continuous, so it stays positive on `[0,a]`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference.Selected

open Harmonic (X)
open Initial.Annulus (Parameters)
open Optical.Lapse (Framed slab)
open Sobolev (axis)
open Terminal (InputChoices PreparedInput components spatialFrame)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p}

theorem form_of_components {B C : BilinearField 𝓘(ℝ,X) X} (h : components B = components C) :
    B = C :=
  funext fun x => Strategy.NormalGraph.form_ext fun i j => congrFun (congrFun (congrFun h x) i) j

/-- The pair of the reversed input is `(g₀,-k₀)`. -/
theorem reversed_pair (D : PreparedInput P) :
    D.reversed.metric = D.metric ∧ D.reversed.second = -D.second := by
  obtain ⟨-,h₁,h₂,-⟩ := D.reversed_pairs
  refine ⟨form_of_components ?_,form_of_components ?_⟩
  · exact D.reversed.components_eq.1.trans (h₁.trans D.components_eq.1.symm)
  · refine D.reversed.components_eq.2.trans (h₂.trans ?_)
    rw [← D.components_eq.2]
    rfl

/-- For either sign the canonical initial frame is the same ordered triple. -/
theorem startFrame_reversed (D : PreparedInput P) : startFrame D.reversed = startFrame D :=
  congrArg Coulomb.InitialFrame.initialFrame (reversed_pair D).1

/-- The canonical initial frame is orthonormal for `g₀`, and its determinant in the labels is
positive. -/
theorem startFrame_positive {N : BufferNumbers} {D : PreparedInput P} (h : Admitted N D) :
    Coulomb.Frame D.metric (startFrame D) ∧
      ∀ x, 0 < (Coulomb.frameArray fun j => startFrame D j x).det :=
  ⟨h.datum.frame,h.datum.determinant_pos⟩

section Framed

variable {S : ℝ} (B : Framed S)

theorem frameArray_det (E : Fin 3 → X) :
    (Coulomb.frameArray E).det = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det E := by
  rw [Basis.det_apply]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  simp [Coulomb.frameArray,Basis.toMatrix_apply]

/-- The determinant of the spatial frame in the labels has one sign on `[0,S] × ℝ³`. -/
theorem frame_sign_constant {z w : Bel.ChartPoint} (hz : z ∈ slab S) (hw : w ∈ slab S)
    (h : 0 < (Coulomb.frameArray fun j => spatialFrame B j z).det) :
    0 < (Coulomb.frameArray fun j => spatialFrame B j w).det := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let e := Strategy.Provisional.originFrame B
  have hb (E : Fin 3 → X) : (Coulomb.frameArray E).det = b.det e * e.det E := by
    rw [frameArray_det]
    exact congrArg (fun f : X [⋀^Fin 3]→ₗ[ℝ] ℝ => f E) (AlternatingMap.eq_smul_basis_det e b.det)
  have h₁ := Strategy.Provisional.spatial_positive B hz
  rw [hb] at h ⊢
  exact mul_pos ((pos_iff_pos_of_mul_pos h).mpr h₁) (Strategy.Provisional.spatial_positive B hw)

end Framed

namespace SelectedProduct

variable {N : BufferNumbers} {D : PreparedInput P} {a : ℝ} (R : SelectedProduct.{u} N D a)

/-- In every selected product the determinant of the spatial frame in the labels stays positive. -/
theorem frame_positive {t : ℝ} (ht : t ∈ Icc 0 a) (x : X) :
    0 < (Coulomb.frameArray fun j => spatialFrame R.product j (t,x)).det := by
  refine frame_sign_constant R.product (z := (0,x)) ⟨left_mem_Icc.mpr R.positive.le,mem_univ _⟩
    ⟨ht,mem_univ _⟩ ?_
  have h : (fun j => spatialFrame R.product j (0,x)) = fun j => startFrame D j x :=
    funext fun j => R.start_frame j x
  rw [h]
  exact (startFrame_positive R.admitted).2 x

end SelectedProduct

end Curvature.LowReference.Selected
