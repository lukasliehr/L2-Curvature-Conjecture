import Curvature.Einstein.ConeSpeed.Direction
import Curvature.Einstein.Frozen.Coefficients

/-!
# Directional cone speed for the symmetric reduction

For `st:einstein-b:cone-speed` test the positive spatial form on
vζ − σpω with σ equal to either sign. This is completion of the
square multiplied by the positive speed v. Sum the scalar inequalities
over the fibre components in the Euclidean state.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein

namespace ConeSpeed

variable {z : Sym 4} {ω : SpatialVector} {v : ℝ}

theorem unit_exists : ∃ ω : SpatialVector, ‖ω‖ = 1 :=
  ⟨EuclideanSpace.single (0 : Fin 3) 1,by simp⟩

theorem bound_pos (hz : z ∈ admissible) (hv : ∀ u, velocityForm z u = 0 → ‖u‖ ≤ v) :
    0 < v := by
  obtain ⟨_,hω⟩ := unit_exists
  exact (directional_pos hz hω).trans_le (directional_le hz hω hv)

private theorem test_square {C : Mat 3} (hC : C.PosDef) (x y : Vec 3) (v p : ℝ) :
    0 ≤ v^2 * (x ⬝ᵥ C *ᵥ x) - 2 * p * v * (y ⬝ᵥ C *ᵥ x) + p^2 * (y ⬝ᵥ C *ᵥ y) := by
  have he : x ⬝ᵥ C *ᵥ y = y ⬝ᵥ C *ᵥ x := by
    rw [dotProduct_mulVec,← mulVec_transpose,
      (Matrix.isHermitian_iff_isSymm.mp hC.isHermitian).eq,dotProduct_comm]
  have h := hC.posSemidef.dotProduct_mulVec_nonneg (v • x - p • y)
  simp only [star_trivial,mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,he] at h
  linear_combination h

theorem signed_speed (hz : z ∈ admissible) (hω : ‖ω‖ = 1) (hv : directional z ω ≤ v)
    {σ : ℝ} (hσ : |σ| = 1) (u p : ℝ) (x : Vec 3) :
    0 ≤ v * (u^2 + a z * p^2 + x ⬝ᵥ c z *ᵥ x) +
      σ * (-2 * (b z ⬝ᵥ ω.ofLp) * p^2 - 2 * p * (ω.ofLp ⬝ᵥ c z *ᵥ x)) := by
  have hp := (directional_pos hz hω).trans_le hv
  have hσ' : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
  have he : σ * (b z ⬝ᵥ ω.ofLp) ≤ |b z ⬝ᵥ ω.ofLp| := by
    simpa only [abs_mul,hσ,one_mul] using le_abs_self (σ * (b z ⬝ᵥ ω.ofLp))
  have hd : 0 ≤ a z * v^2 - 2 * (σ * (b z ⬝ᵥ ω.ofLp)) * v - ω.ofLp ⬝ᵥ c z *ᵥ ω.ofLp := by
    linarith only [discriminant hz hv,mul_le_mul_of_nonneg_right he hp.le]
  have h := test_square (c_pos hz) x ω.ofLp v (σ*p)
  rw [mul_pow,hσ',one_mul] at h
  apply le_of_mul_le_mul_left _ hp
  linear_combination h + p^2 * hd + sq_nonneg (v*u)

end ConeSpeed

namespace Frozen
open ConeSpeed
open Wave (Point Eucl)

variable {z : Sym 4} {ω : SpatialVector} {v : ℝ} {q : ℕ}

theorem scalar_flux (z : Sym 4) (ω : SpatialVector) (u p : ℝ) (x : Vec 3) :
    (∑ j, ω j * (coords u p x ⬝ᵥ scalarA z.val j *ᵥ coords u p x)) =
      -2 * (b z ⬝ᵥ ω.ofLp) * p^2 - 2 * p * (ω.ofLp ⬝ᵥ c z *ᵥ x) := by
  simp only [scalarA_form]
  simp only [dotProduct,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by unfold b c; ring

theorem scalar_speed (hz : z ∈ admissible) (hω : ‖ω‖ = 1)
    (hv : directional z ω ≤ v) (Y : Eucl 5) :
    |∑ j, ω j * ⟪Y,(scalarA z.val j).toEuclideanLin Y⟫| ≤
      v * ⟪Y,(scalarA₀ z.val).toEuclideanLin Y⟫ := by
  simp only [← matrix_form_inner]
  obtain ⟨u,p,x,hx⟩ := coords_surjective Y.ofLp
  rw [hx,scalar_flux,scalarA₀_form,abs_le]
  change - (v * (u^2 + a z * p^2 + x ⬝ᵥ c z *ᵥ x)) ≤ _ ∧ _ ≤
    v * (u^2 + a z * p^2 + x ⬝ᵥ c z *ᵥ x)
  exact ⟨by linarith only [signed_speed hz hω hv (σ := 1) (by norm_num) u p x],
    by linarith only [signed_speed hz hω hv (σ := -1) (by norm_num) u p x]⟩

theorem state_speed (hz : z ∈ admissible) (hω : ‖ω‖ = 1)
    (hv : directional z ω ≤ v) (Y : State q) :
    |∑ j, ω j * ⟪Y,A q z.val j Y⟫| ≤ v * ⟪Y,A₀ q z.val Y⟫ := by
  simp only [A,A₀,inner_tensor,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ => scalar_speed hz hω hv (column Y k))

theorem speedAt_of_bound (hz : z ∈ admissible)
    (hv : ∀ u : SpatialVector, prepend 1 u.ofLp ⬝ᵥ z.val *ᵥ prepend 1 u.ofLp = 0 → ‖u‖ ≤ v)
    (q : ℕ) {g : Point 3 → Mat 4} {p : Point 3} (he : g p = z.val) :
    (system q g).SpeedAt v p := by
  refine ⟨(bound_pos hz hv).le,fun ω hω Y => ?_⟩
  simp only [system,he]
  exact state_speed hz hω (directional_le hz hω hv) Y

end Frozen
end Curvature.Einstein
