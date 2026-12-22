import Curvature.Optical.Massive.Leaf.Comparison
import Curvature.Sharp.Frame.Omega

/-!
# The oriented frame as a sharp leaf

In `st:ff110-1:leaf`, the skew connection matrix has two equal
squared off-diagonal entries. Using the lower metric bound on the
metric dual of the rotation form controls the sum over the two
orthonormal directions by the coordinate square sum.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sharp.Frame (Leaf frameLength basis)
open Sobolev (axis)

namespace Plane

variable (P : Plane)

def rotationForm (x : X) : X →L[ℝ] ℝ :=
  ((P.g x).flip (P.e x 1)).comp (fderiv ℝ (fun y => P.e y 0) x +
    (Chart.christoffel P.g x).flip (P.e x 0))

theorem rotation_apply (x v : X) : P.rotationForm x v = P.rotation x v := rfl

theorem rotation_inner (x v : X) : P.rotation x v = ⟪v,P.Γ x⟫_ℝ := by
  rw [← P.rotation_apply,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  conv_lhs => rw [← Sobolev.sum_coord_axis v]
  simp only [map_sum,map_smul,smul_eq_mul,dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Plane

namespace Small

variable {C₀ h η : ℝ} (D : Small C₀ h η)

def unboundedLeaf : Leaf (4*C₀) ⊤ :=
  ⟨D.sharpPlane,D.e,D.regular,D.ortho,le_top⟩

theorem length_sq (x : X) :
    frameLength D.sharpPlane D.e x ^ 2 = 2 * ∑ i, D.rotation x (D.e x i)^2 := by
  let L := D.unboundedLeaf
  refine (L.square_length x).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let v := L.e x i
  have hd (j) : L.omega x v j j = 0 := by linarith only [L.omega_skew x v j j]
  change ∑ j, ∑ k, L.omega x v k j ^ 2 = 2 * L.omega x v 1 0 ^ 2
  simp only [Fin.sum_univ_two,hd,L.omega_skew x v 0 1]
  ring

theorem rotation_sq (x : X) : (∑ i, D.rotation x (D.e x i)^2) ≤ 2 * ‖D.Γ x‖^2 := by
  let v := (D.unboundedLeaf.flat x).symm (D.rotationForm x).toLinearMap
  have hv (w : X) : D.g x v w = D.rotation x w :=
    DFunLike.congr_fun ((D.unboundedLeaf.flat x).apply_symm_apply _) w
  have he : D.g x v v = ∑ i, D.rotation x (D.e x i)^2 := by
    refine ((D.orthogonal x).squared v).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [← (D.orthogonal x).coord]
    exact congrArg (· ^ (2:ℕ)) (hv (D.e x i))
  have hl := (D.bounds_two x v).1
  have hu : D.g x v v ≤ ‖v‖ * ‖D.Γ x‖ := by rw [hv,D.rotation_inner]; exact real_inner_le_norm _ _
  rw [← he]
  nlinarith only [hl,hu,sq_nonneg (‖v‖ - 2*‖D.Γ x‖)]

theorem length_le (x : X) : frameLength D.sharpPlane D.e x ≤ 2 * ‖D.Γ x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [D.length_sq,mul_pow]
  linarith only [D.rotation_sq x]

theorem length_L4 :
    eLpNorm (frameLength D.sharpPlane D.e) 4 volume ≤ ENNReal.ofReal (2*(C₀*η)) := by
  have he (x : X) : ‖frameLength D.sharpPlane D.e x‖ ≤ 2 * ‖D.Γ x‖ :=
    (Real.norm_of_nonneg (D.unboundedLeaf.length_nonneg x)).trans_le (D.length_le x)
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall he) 4).trans
    (mul_le_mul_right D.rotation_L4 _)

def leaf : Leaf (4*C₀) where
  P := D.sharpPlane
  e := D.e
  smooth := D.regular
  ortho := D.ortho
  bound := by
    have hh := mul_le_mul_of_nonneg_left D.bounds.size.2 D.positive.le
    exact D.length_L4.trans (ENNReal.ofReal_le_ofReal (by linarith only [hh,D.positive]))

theorem leaf_measure : D.leaf.P.μ = D.area := rfl

end Small
end Curvature.Optical.Massive
