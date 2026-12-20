import Curvature.Analysis.MatrixEstimates
import Curvature.Measure.SpectralBounds
import Curvature.Sobolev.SchwartzCoordinates

/-!
# The scalar and pointwise elliptic energy estimates

Part 3, Lemma 11.30 (`st:cz-b:difference-quotient`), Step 2.
Completing the square before integrating leaves the signed residual
of the differentiated equation. Its integral will cancel by parts.
-/

open Matrix
open scoped Matrix.Norms.Frobenius RealInnerProductSpace

noncomputable section

namespace Curvature.Elliptic.DifferenceQuotient

open Sobolev

variable {d : ℕ} {a b L M : ℝ}

abbrev Coefficient (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def factor (a b : ℝ) := Real.sqrt ((max 1 (2*b)) ^ 2 / a ^ 2 + 4 / a)

def constant (d : ℕ) (a b : ℝ) := (d : ℝ) * factor a b

theorem factor_nonneg (a b : ℝ) : 0 ≤ factor a b := Real.sqrt_nonneg _

theorem scalar_energy (ha : 0 < a) {F X Y C : ℝ} (hF : 0 ≤ F) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : a * X ^ 2 ≤ C + F * (X + 2*Y) + 2*b*X*Y) :
    X ^ 2 ≤ factor a b ^ 2 * (F+Y) ^ 2 + 2/a * C := by
  let m := max 1 (2*b)
  have he : a * X ^ 2 ≤ C + m*(F+Y)*X + 2*(F+Y)^2 := by
    refine h.trans ?_
    have h₁ := mul_le_mul_of_nonneg_right (show 1 ≤ m from le_max_left _ _)
      (mul_nonneg hF hX)
    have h₂ := mul_le_mul_of_nonneg_right (show 2*b ≤ m from le_max_right _ _)
      (mul_nonneg hX hY)
    nlinarith [mul_nonneg hF hY, sq_nonneg F, sq_nonneg Y]
  have hs : factor a b ^ 2 = m ^ 2 / a ^ 2 + 4 / a :=
    Real.sq_sqrt (by positivity)
  rw [hs]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left he ha.le, sq_nonneg (a*X-m*(F+Y))]

theorem matrix_bound {Q : Coefficient d} (hQ : Q.IsSymm) (ha : 0 < a) (hab : a ≤ b)
    (hq : ∀ v : Domain d, a * ‖v‖ ^ 2 ≤ ⟪euclideanOperator Q v,v⟫ ∧
      ⟪euclideanOperator Q v,v⟫ ≤ b * ‖v‖ ^ 2) (v : Domain d) :
    ‖euclideanOperator Q v‖ ≤ b * ‖v‖ := by
  have hh := Matrix.isHermitian_iff_isSymm.mpr hQ
  let e := hh.eigenvectorBasis
  let A := euclideanOperator Q
  have hv : ∀ z : Domain d, a * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ Q *ᵥ z.ofLp ∧
      z.ofLp ⬝ᵥ Q *ᵥ z.ofLp ≤ b * ‖z‖ ^ 2 := by
    intro z
    rw [matrix_form_inner, real_inner_comm]
    exact hq z
  have hs := (spectral_bounds hh a b).mp hv
  have hm : Q.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hh
  have he (i) : A (e i) = hh.eigenvalues i • e i := by
    apply PiLp.ext
    intro j
    exact congrFun (hh.mulVec_eigenvectorBasis i) j
  have hb := ha.trans_le hab
  apply le_of_sq_le_sq _ (by positivity)
  change ‖A v‖ ^ 2 ≤ _
  rw [← e.sum_sq_norm_inner_right, mul_pow, ← e.sum_sq_norm_inner_right v, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hx : ⟪e i,A v⟫ = ⟪A (e i),v⟫ := (hm _ _).symm
  rw [hx, he, real_inner_smul_left, norm_mul, Real.norm_of_nonneg (ha.le.trans (hs i).1), mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha.le.trans (hs i).1) (hs i).2 _) (sq_nonneg _)

/-- The cutoff test has derivative `t² z + (2 t w) e`. Here `z` is the
gradient of one component of the original gradient `v`, and `e` is
the gradient of the cutoff. -/
theorem pointwise_energy {Q B : Coefficient d} (hQ : Q.IsSymm)
    (ha : 0 < a) (hab : a ≤ b) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hq : ∀ v : Domain d, a * ‖v‖ ^ 2 ≤ ⟪euclideanOperator Q v,v⟫ ∧
      ⟪euclideanOperator Q v,v⟫ ≤ b * ‖v‖ ^ 2) (hB : ‖B‖ ≤ L)
    (j : Fin d) (v z e : Domain d) (he : ‖e‖ ≤ M)
    (t r : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let T := t ^ 2 • z + (2*t*v j) • e
    ‖t • z‖ ^ 2 ≤ factor a b ^ 2 * (‖r‖ + (L+M)*‖v‖) ^ 2 +
      2/a * (⟪euclideanOperator Q z + euclideanOperator B v,T⟫ - r * T j) := by
  intro T
  have hb := ha.trans_le hab
  have ht₀ := ht.1
  let Y := M * ‖v‖
  let X := t * ‖z‖
  have hx : 0 ≤ X := mul_nonneg ht₀ (norm_nonneg _)
  have hy : 0 ≤ Y := mul_nonneg hM (norm_nonneg _)
  have hw : ‖2*t*v j‖ ≤ 2*t*‖v‖ := by
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2*t)]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v j) (by positivity)
  have hcross : ‖(2*t*v j) • e‖ ≤ 2*t*Y := by
    rw [norm_smul]
    exact (mul_le_mul hw he (norm_nonneg _) (by positivity)).trans_eq (by unfold Y; ring)
  have hT : ‖T‖ ≤ X + 2*Y := by
    refine (norm_add_le _ _).trans ((add_le_add le_rfl hcross).trans ?_)
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ = t * (X + 2*Y) := by unfold X; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ht.2
  have hqT : a * X ^ 2 ≤ ⟪euclideanOperator Q z, T⟫ + 2*b*X*Y := by
    have hc := (abs_real_inner_le_norm (euclideanOperator Q z) ((2*t*v j) • e)).trans
      (mul_le_mul (matrix_bound hQ ha hab hq z) hcross (norm_nonneg _) (by positivity))
    have hh := mul_le_mul_of_nonneg_left (hq z).1 (sq_nonneg t)
    unfold X T
    rw [inner_add_right, real_inner_smul_right]
    nlinarith [(abs_le.mp hc).1]
  have hbT : |⟪euclideanOperator B v,T⟫| ≤ L*‖v‖*(X+2*Y) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul
      ((euclideanOperator B).le_of_opNorm_le ((opNorm_le_frobenius B).trans hB) v)
      hT (norm_nonneg _) (by positivity))
  have hrT : |r*T j| ≤ ‖r‖*(X+2*Y) := by
    rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le T j).trans hT) (norm_nonneg _)
  rw [norm_smul, Real.norm_of_nonneg ht₀,
    show ‖r‖ + (L+M)*‖v‖ = (‖r‖ + L*‖v‖) + Y by unfold Y; ring]
  apply scalar_energy ha (by positivity) hx hy
  rw [inner_add_left]
  linarith [(abs_le.mp hbT).1, (abs_le.mp hrT).2]

end Curvature.Elliptic.DifferenceQuotient
