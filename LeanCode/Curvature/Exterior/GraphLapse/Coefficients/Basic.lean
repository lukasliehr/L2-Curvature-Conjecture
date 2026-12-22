import Curvature.Einstein.ConstraintFields
import Curvature.Exterior.PhaseInverse
import Curvature.Parabolic.GraphSetting.Coordinates

/-!
# Scalar equation coefficients on a maximal graph

For `st:fd094-1:graph-lapse`, use the Levi-Civita coefficients of the
actual metric in the spatial coordinates. The source contracts both
slots of both second forms using that same inverse.
-/

open Filter Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Exterior.GraphLapse

open Angular (Space)
open Parabolic.Graph (Field)
open Einstein (Mat)
open RicciCoordinates (Γ coord_regular)
open Weighted.TensorChange (Comparable)

def A (h : Field) (z : Space) := (h z)⁻¹

def B (h : Field) (z : Space) : Space :=
  WithLp.toLp 2 fun k => -(∑ i, ∑ j, A h z i j * Γ h k i j z)

def W (h l : Field) : Space → ℝ := Einstein.ConstraintFields.normSq h l

theorem B_apply (h : Field) (z : Space) (k : Fin 3) :
    B h z k = -(∑ i, ∑ j, A h z i j * Γ h k i j z) := rfl

theorem W_apply (h l : Field) (z : Space) :
    W h l z = ∑ i, ∑ j, ∑ a, ∑ b, A h z i a * A h z j b * l z i j * l z a b := rfl

variable {h l : Field} {U : Set Space} {z : Space}

theorem smooth_A (hh : ContDiffOn ℝ ∞ h U) (hp : ∀ y ∈ U, (h y).PosDef) :
    ContDiffOn ℝ ∞ (A h) U :=
  MatrixBounds.smooth_inverse hh fun _ hy => (hp _ hy).det_pos.ne'

theorem smooth_Γ (ho : IsOpen U) (hh : ContDiffOn ℝ ∞ h U) (hp : ∀ y ∈ U, (h y).PosDef)
    (k i j : Fin 3) : ContDiffOn ℝ ∞ (Γ h k i j) U := by
  have hd (i : Fin 3) : ContDiffOn ℝ ∞ (fun z => RicciCoordinates.grad h z i) U :=
    (hh.fderiv_of_isOpen ho (m := ∞) (by simp)).clm_apply contDiffOn_const
  refine contDiffOn_const.mul (ContDiffOn.sum fun a _ => ?_)
  exact (coord_regular (smooth_A hh hp) k a).mul
    (((coord_regular (hd i) j a).add (coord_regular (hd j) i a)).sub (coord_regular (hd a) i j))

theorem smooth_B (ho : IsOpen U) (hh : ContDiffOn ℝ ∞ h U) (hp : ∀ y ∈ U, (h y).PosDef) :
    ContDiffOn ℝ ∞ (B h) U := by
  refine (contDiffOn_piLp 2).mpr fun k => ?_
  simp only [B_apply]
  exact (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (coord_regular (smooth_A hh hp) i j).mul (smooth_Γ ho hh hp k i j)).neg

theorem smooth_W (hh : ContDiffOn ℝ ∞ h U) (hl : ContDiffOn ℝ ∞ l U)
    (hp : ∀ y ∈ U, (h y).PosDef) : ContDiffOn ℝ ∞ (W h l) U := by
  have ha := smooth_A hh hp
  unfold W Einstein.ConstraintFields.normSq
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ContDiffOn.sum fun a _ =>
    ContDiffOn.sum fun b _ =>
      (((coord_regular ha i a).mul (coord_regular ha j b)).mul (coord_regular hl i j)).mul
        (coord_regular hl a b)

theorem comparable_A (hp : (h z).PosDef) (hc : Comparable (h z) (1/2) 2) :
    Comparable (A h z) (1/2) 2 := by
  have hs := Matrix.isHermitian_iff_isSymm.mp hp.isHermitian
  rw [one_div] at hc ⊢
  exact PhaseInverse.comparable hs hc one_le_two

end Curvature.Exterior.GraphLapse
