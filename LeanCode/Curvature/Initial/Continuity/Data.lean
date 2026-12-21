import Curvature.Parabolic.GraphSetting
import Curvature.Geometry.DifferentialBianchi.Lower
import Curvature.Calculus.MatrixBounds

/-!
# Cartesian and geometric lengths on prepared data

Definition 45.1(A1),(A4), `st:initial-cont:setting`. The two
derivative slots in the Cartesian norm are ordered. For geometric
lengths the frame is the positive square root of the inverse metric
in the fixed Cartesian axes. The density is relative to Borel volume.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.Continuity
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Mat grad hess field)
open Sobolev (axis)

def orderedLength (g : Field) (x : Ambient) : ℝ :=
  √(‖g x - 1‖^2 + (∑ i, ‖grad g x i‖^2) + ∑ i, ∑ j, ‖hess g x i j‖^2)

def orderedNorm (g : Field) := eLpNorm (orderedLength g) 2 volume

def dV (g : Field) : Measure Ambient :=
  volume.withDensity fun x => ENNReal.ofReal (√(g x).det)

open scoped MatrixOrder in
def invRoot (G : Mat 3) : Mat 3 := CFC.sqrt G⁻¹

def frame (G : Mat 3) (i : Fin 3) := euclideanOperator (invRoot G) (axis i)

def norm₂ (G : Mat 3) (T : Ambient → Ambient → ℝ) :=
  √(∑ i, ∑ j, T (frame G i) (frame G j)^2)

def norm₃ (G : Mat 3) (T : Ambient → Ambient → Ambient → ℝ) :=
  √(∑ i, ∑ j, ∑ l, T (frame G i) (frame G j) (frame G l)^2)

def ricciLength (g : Field) (x : Ambient) :=
  norm₂ (g x) fun u v => Chart.ricci (field g) x u v

def tensorLength (g k : Field) (x : Ambient) :=
  norm₂ (g x) fun u v => field k x u v

def derivativeLength (g k : Field) (x : Ambient) :=
  norm₃ (g x) (Chart.formD (field g) (field k) x)

def geometricNorm (g k : Field) :=
  eLpNorm (ricciLength g) 2 (dV g) + eLpNorm (tensorLength g k) 2 (dV g) +
    eLpNorm (derivativeLength g k) 2 (dV g)

theorem orderedLength_sq (g : Field) (x : Ambient) :
    orderedLength g x ^ 2 =
      ‖g x - 1‖^2 + (∑ i, ‖grad g x i‖^2) + ∑ i, ∑ j, ‖hess g x i j‖^2 :=
  Real.sq_sqrt (by positivity)

variable {G : Mat 3}

open scoped MatrixOrder in
theorem invRoot_sq (hG : G.PosDef) : invRoot G ^ 2 = G⁻¹ :=
  CFC.sq_sqrt G⁻¹ hG.inv.posSemidef.nonneg

open scoped MatrixOrder in
theorem invRoot_pos (hG : G.PosDef) : (invRoot G).PosDef := by
  have hn : (invRoot G).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G⁻¹)
  apply hn.posDef_iff_isUnit.mpr
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  intro h
  have hh := hG.inv.det_pos
  rw [← invRoot_sq hG,Matrix.det_pow,h] at hh
  norm_num at hh

open scoped MatrixOrder in
@[simp] theorem invRoot_one : invRoot 1 = 1 := by simp [invRoot]

@[simp] theorem frame_one (i : Fin 3) : frame 1 i = axis i := by
  rw [frame,invRoot_one,euclideanOperator_one]

theorem dV_ac (g : Field) : dV g ≪ volume := withDensity_absolutelyContinuous _ _

end Curvature.Initial.Continuity
