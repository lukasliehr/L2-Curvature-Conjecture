import Curvature.Exterior.ModelData
import Curvature.Registration.EndModel.Cylinder
import Curvature.Registration.EndModel.Zero

/-!
# The reflected column inside the canonical model

In Step 2 of `st:fd094-1:comparison`, reverse the time coordinate
of the target column. Its differential is the scale times a linear
isometry fixing every spatial vector. The normalizing factor on
the pulled back metric cancels both copies of the scale.
-/

open Filter Metric Set
open scoped Matrix Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.Column.Reflected

open Einstein (X SpatialVector Sym point spacePart metric eta)
open Einstein.FixedCylinder (Development)
open Registration.SmallGraph (cylinder)
open Sobolev (axis)

def D := euclideanOperator eta.val

def C (ρ : ℝ) (p : SpatialVector) (z : X) := point 0 p + ρ • D z

def both : Chart.Form X →L[ℝ] Chart.Form X :=
  (ContinuousLinearMap.compL ℝ X (X →L[ℝ] ℝ) (X →L[ℝ] ℝ) (D.precomp ℝ)).comp
    ((ContinuousLinearMap.compL ℝ X X (X →L[ℝ] ℝ)).flip D)

def model (ρ : ℝ) (p : SpatialVector) (G : X → Sym 4) (z : X) :=
  both (metric G (C ρ p z))

theorem both_apply (B : Chart.Form X) (v w : X) : both B v w = B (D v) (D w) := rfl

theorem model_apply (ρ : ℝ) (p : SpatialVector) (G : X → Sym 4) (z v w : X) :
    model ρ p G z v w = metric G (C ρ p z) (D v) (D w) := rfl

theorem D_apply (z : X) (i : Fin 4) : D z i = (if i = 0 then (-1:ℝ) else 1) * z i := by
  change (eta.val *ᵥ z.ofLp) i = _
  rw [eta,Einstein.symmetric,Matrix.mulVec_diagonal]

@[simp] theorem D_time (z : X) : D z 0 = -z 0 := by simp [D_apply]

@[simp] theorem D_space (z : X) : spacePart (D z) = spacePart z := by
  ext i
  simp [spacePart,D_apply]

@[simp] theorem D_point (t : ℝ) (x : SpatialVector) : D (point t x) = point (-t) x := by
  ext i
  cases i using Fin.cases <;> simp [D_apply]

@[simp] theorem D_spatial (x : SpatialVector) : D (point 0 x) = point 0 x := by simp

theorem D_axis (i : Fin 4) :
    D (axis i) = (if i = 0 then (-1:ℝ) else 1) • axis i := by
  ext k
  rw [PiLp.smul_apply,smul_eq_mul,D_apply]
  by_cases h : k = i
  · subst k
    simp
  simp [axis,h]

@[simp] theorem D_zero : D (axis 0) = -axis 0 := by rw [D_axis]; simp

@[simp] theorem D_D (z : X) : D (D z) = z := by
  rw [D,← euclideanOperator_mul,Einstein.eta_mul_self,euclideanOperator_one]

@[simp] theorem D_norm (z : X) : ‖D z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [D,← gram_matrix_form,(Einstein.symm eta).eq,Einstein.eta_mul_self,
    Matrix.one_mulVec,← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial]

theorem D_maps : MapsTo D (cylinder 1 6) (cylinder 1 6) :=
  fun _ hz => ⟨by rw [D_time,abs_neg]; exact hz.1,by rw [D_space]; exact hz.2⟩

theorem C_placement (ρ : ℝ) (p : SpatialVector) (z : X) :
    C ρ p z = placement (16*ρ) p (D z) := by
  rw [C,placement,lengthScale,show 16*ρ/16 = ρ by ring]

@[simp] theorem C_time (ρ : ℝ) (p : SpatialVector) (z : X) :
    C ρ p z 0 = -ρ * z 0 := by
  rw [C_placement,placement_time,D_time,lengthScale]
  ring

@[simp] theorem C_space (ρ : ℝ) (p : SpatialVector) (z : X) :
    spacePart (C ρ p z) = p + ρ • spacePart z := by
  rw [C_placement,placement_space,D_space,lengthScale,show 16*ρ/16 = ρ by ring]

theorem C_point (ρ : ℝ) (p : SpatialVector) (t : ℝ) (x : SpatialVector) :
    C ρ p (point t x) = point (-ρ*t) (p + ρ • x) := by
  rw [← Einstein.point_spacePart (C ρ p (point t x))]
  simp

theorem C_smooth (ρ : ℝ) (p : SpatialVector) : ContDiff ℝ ∞ (C ρ p) :=
  contDiff_const.add (D.contDiff.const_smul ρ)

theorem C_deriv (ρ : ℝ) (p : SpatialVector) (z : X) :
    HasFDerivAt (C ρ p) (ρ • D) z :=
  (D.hasFDerivAt.const_smul ρ).const_add _

theorem pullback {ρ : ℝ} (hρ : 0 < ρ) (p : SpatialVector) (G : X → Sym 4) (z v w : X) :
    model ρ p G z v w = (ρ^2)⁻¹ * metric G (C ρ p z)
      (fderiv ℝ (C ρ p) z v) (fderiv ℝ (C ρ p) z w) := by
  simp only [(C_deriv ρ p z).fderiv,smul_apply,map_smul,smul_eq_mul,model_apply]
  field_simp

end Curvature.Exterior.Column.Reflected
