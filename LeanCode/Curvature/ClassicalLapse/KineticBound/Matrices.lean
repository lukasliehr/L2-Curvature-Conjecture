import Curvature.Geometry.NormalEvolution.Trace
import Curvature.Analysis.CompactParameter

/-!
# Algebra of kinetic energy in a fixed frame

Differentiating the shape matrix cancels the quadratic second-form
terms before taking its square trace. Only at the evaluation time
is the fixed basis assumed orthonormal.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.ClassicalLapse.Kinetic
open RicciCoordinates (Mat coord)

def sumSq (G K : Mat 3) := ∑ i, ∑ j, (G⁻¹*K) i j * (G⁻¹*K) j i

theorem sumSq_eq (G K : Mat 3) (hg : G.IsSymm) (hk : K.IsSymm) :
    sumSq G K = ∑ i, ∑ j, ∑ a, ∑ c, G⁻¹ i a * G⁻¹ j c * K i j * K a c := by
  unfold sumSq
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2
    ext a
    rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [hg.inv.apply j c,hk.apply i j]
  ring

def ofMatrix : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Mat 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := Matrix.of
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

variable {J : Set ℝ} {K G : ℝ → Mat 3} {B H : Mat 3} {t n : ℝ}

theorem matrix_derivative
    (hd : ∀ i j, HasDerivWithinAt (fun s => K s i j) (B i j) J t) :
    HasDerivWithinAt K B J t := by
  have h : HasDerivWithinAt (fun s => fun i j => K s i j) (fun i j => B i j) J t :=
    hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mpr (hd i)
  exact ofMatrix.hasFDerivAt.comp_hasDerivWithinAt t h

theorem shape_derivative (he : G t = 1)
    (hg : HasDerivWithinAt G ((-2*n) • K t) J t)
    (hk : HasDerivWithinAt K (-H + n • (B - (2:ℝ) • (K t * K t))) J t) :
    HasDerivWithinAt (fun s => (G s)⁻¹ * K s) (n • B - H) J t := by
  have hu : IsUnit (G t) := he.symm ▸ isUnit_one
  have ha := (hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit).comp_hasDerivWithinAt t hg
  have hi : HasDerivWithinAt (fun s => (G s)⁻¹)
      ((2*n) • ((G t)⁻¹ * K t * (G t)⁻¹)) J t := by
    simp_rw [Matrix.nonsing_inv_eq_ringInverse]
    rw [show Ring.inverse (G t) = ↑(hu.unit⁻¹) from Ring.inverse_unit hu.unit]
    simpa only [Function.comp_def, neg_apply,ContinuousLinearMap.mulLeftRight_apply,
      Matrix.mul_smul,Matrix.smul_mul,neg_mul,mul_neg,neg_smul,neg_neg] using! ha
  have hd := hi.mul hk
  rw [he,Matrix.inv_eq_left_inv (Matrix.one_mul _),one_mul,mul_one,one_mul,Matrix.smul_mul,smul_sub,smul_smul,
    mul_comm n (2:ℝ)] at hd
  rw [show n • B - H = (2*n) • (K t * K t) +
    (-H + (n • B - (2*n) • (K t * K t))) by abel]
  exact hd

theorem square_trace_derivative (he : G t = 1) (hs : (K t).IsSymm)
    (hg : HasDerivWithinAt G ((-2*n) • K t) J t)
    (hk : HasDerivWithinAt K (-H + n • (B - (2:ℝ) • (K t * K t))) J t) :
    HasDerivWithinAt (fun s => sumSq (G s) (K s))
      (2 * (n * (∑ i, ∑ j, K t i j * B i j) - ∑ i, ∑ j, K t i j * H i j)) J t := by
  let L s := (G s)⁻¹ * K s
  let W := n • B - H
  have h (i j) : HasDerivWithinAt (fun s => L s i j) (W i j) J t :=
    (coord i j).hasFDerivAt.comp_hasDerivWithinAt t (shape_derivative he hg hk)
  have hd := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ => (h i j).mul (h j i)
  have h₀ : L t = K t := by simp [L,he]
  have h₁ : ∑ i, ∑ j, W i j * L t j i = ∑ i, ∑ j, L t i j * W j i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h₂ : (∑ i, ∑ j, W i j * L t j i) =
      n * (∑ i, ∑ j, K t i j * B i j) - ∑ i, ∑ j, K t i j * H i j := by
    simp only [h₀,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs.apply i j,show W i j = n * B i j - H i j from rfl]
    ring
  simp only [Finset.sum_add_distrib,← h₁,h₂,← two_mul] at hd
  exact hd

end Curvature.ClassicalLapse.Kinetic
