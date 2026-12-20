import Curvature.Harmonic.InteriorHessian.Contraction
import Curvature.Geometry.RicciCoordinates.Algebra

/-!
# The Frobenius inner product on metric entries

For `sc:harmonic:interior-H2` and `sc:harmonic:strong-fixed-chart`,
use the same matrix type for ordered Hilbert arrays and Ricci contractions.
-/

open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.InteriorHessian

open Extension.Ball.Density (Hessian)
open RicciCoordinates (Mat)

/-- Use the Frobenius norm already in force for the metric entries.
This structure can be installed locally when using a Hilbert-space lemma. -/
@[implicit_reducible] def frobeniusInner (d : ℕ) : InnerProductSpace ℝ (Mat d) where
  inner A B := ∑ i, ∑ j, A i j * B i j
  norm_sq_eq_re_inner A := by simpa [sq] using frobenius_norm_sq A
  conj_inner_symm A B := by simp [mul_comm]
  add_left A B C := by simp [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  smul_left A B c := by simp [Matrix.smul_apply, Finset.mul_sum, mul_assoc]

theorem contract_principal (A : Mat 3) (T : Hessian 3 (Mat 3)) :
    contract A T = Matrix.of (RicciCoordinates.principal A (fun i j => T i j)) := by
  ext i j
  simp [contract, Matrix.sum_apply, RicciCoordinates.principal]

end Curvature.Harmonic.InteriorHessian
