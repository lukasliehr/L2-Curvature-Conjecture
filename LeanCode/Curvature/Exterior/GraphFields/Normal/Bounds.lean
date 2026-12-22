import Curvature.Exterior.GraphJets.Coefficients
import Curvature.Exterior.Velocity.Height.Flat
import Curvature.Parabolic.GraphCoefficients.Bilinear

/-!
# The dual of the graph conormal on the compact comparison set

For `st:fd094-1:graph-fields`, estimate the inverse defect in the
Frobenius norm. Multiplication by the flat Lorentz matrix on either
side preserves that norm. The bound also controls its Euclidean
operator norm and gives a positive margin for the normalization.
-/

open Filter Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Real RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.GraphFields.Normal

open Einstein (X Mat SpatialVector point eta spacePart)
open GraphJets (θ)
open GraphJets.Coefficients (State K K_subset)
open RicciCoordinates (form)
open Sobolev (axis)

def conormal (p : SpatialVector) : X := point 1 (-p)

def raised (P : State) := euclideanOperator P.1⁻¹ (conormal P.2)

def denominator (P : State) := -⟪conormal P.2,raised P⟫

def normal (P : State) := -(√(denominator P))⁻¹ • raised P

theorem conormal_pair (p : SpatialVector) (v : X) :
    ⟪conormal p,v⟫ = θ p v := by
  rw [θ, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_succ,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  simp [conormal, spacePart, sub_eq_add_neg]

theorem conormal_norm (p : SpatialVector) : ‖conormal p‖^2 = 1 + ‖p‖^2 := by
  rw [← real_inner_self_eq_norm_sq,conormal_pair,θ,conormal,Einstein.point_time,
    Einstein.spacePart_point,inner_neg_right,real_inner_self_eq_norm_sq,sub_neg_eq_add]

variable {P : State}

theorem inverse_defect (hp : P ∈ K) : ‖P.1⁻¹ - eta.val‖ ≤ 1/7 := by
  let A := P.1⁻¹ - eta.val
  let E := P.1 - eta.val
  have he : ‖E‖ ≤ 1/8 := hp.2.1
  have hη : eta.valᵀ * eta.val = 1 := by rw [(Einstein.symm eta).eq, Einstein.eta_mul_self]
  have hi := isUnit_iff_ne_zero.mpr (K_subset hp).1
  have hA : A = -((A*E + eta.val*E)*eta.val) := by
    rw [← Matrix.add_mul, show A + eta.val = P.1⁻¹ from sub_add_cancel _ _]
    unfold E
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hi, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, Einstein.eta_mul_self, Matrix.mul_one, neg_sub]
  have h : ‖A‖ ≤ ‖A‖ * (1/8) + 1/8 := by
    calc
      _ = ‖A*E + eta.val*E‖ := by
        conv_lhs => rw [hA, norm_neg, frobenius_right _ hη]
      _ ≤ ‖A*E‖ + ‖eta.val*E‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [frobenius_left _ hη]
        exact add_le_add ((Matrix.frobenius_norm_mul _ _).trans
          (mul_le_mul_of_nonneg_left he (norm_nonneg _))) he
  change ‖A‖ ≤ 1/7
  linarith

theorem dual_bound (hp : P ∈ K) :
    ⟪conormal P.2,raised P⟫ ≤ -1 + ‖P.2‖^2 + (1+‖P.2‖^2)/7 := by
  let q := conormal P.2
  have hi := (opNorm_le_frobenius _).trans (inverse_defect hp)
  have he := (le_abs_self _).trans ((Parabolic.Graph.form_bound (P.1⁻¹ - eta.val) q q).trans
    (mul_le_mul_of_nonneg_right hi (by positivity)))
  rw [Parabolic.Graph.form_sub, Velocity.flat_self, Parabolic.Graph.form_inner, ← sq,
    conormal_norm] at he
  have ht : q 0 = 1 := rfl
  have hs : spacePart q = -P.2 := Einstein.spacePart_point _ _
  rw [ht,hs,norm_neg] at he
  change ⟪q,euclideanOperator P.1⁻¹ q⟫ ≤ _
  linarith

theorem margin (hp : P ∈ K) : 11/14 ≤ denominator P := by
  have hs : ‖P.2‖ ≤ 1/4 := hp.2.2
  unfold denominator
  linarith only [dual_bound hp,pow_le_pow_left₀ (norm_nonneg _) hs 2]

theorem positive (hp : P ∈ K) : 0 < denominator P :=
  lt_of_lt_of_le (by norm_num) (margin hp)

theorem raised_pair (hp : P ∈ K) (v : X) :
    form P.1 (raised P) v = θ P.2 v := by
  rw [RicciCoordinates.form_symm hp.1,Parabolic.Graph.form_inner,raised,
    ← euclideanOperator_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (K_subset hp).1),
    euclideanOperator_one,real_inner_comm,conormal_pair]

end Curvature.Exterior.GraphFields.Normal
