import Curvature.Optical.PhaseSlab.AngularObjects
import Curvature.Optical.PhaseSlab.Norms

/-!
# Hilbert-Schmidt lengths with spatial and angular slots

For (N3) of `st:geometry-scope:setting` and for `st:fd093-1:face`. The observer pairing of
covariant tensors is a bilinear form on their space, so the length of a map from the angular plane
to spatial tensors is the square sum over a round orthonormal basis and an orthonormal frame.
-/

open Set Module Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.PhaseSlab

open Angular (Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    (D : NormalSlab J E M) (p : ℝ × M) {r : ℕ} {θ : Sphere}

/-- The observer pairing of covariant tensors as a bilinear form. -/
def tensorForm (r : ℕ) : Form ((ℝ × E) [×r]→L[ℝ] ℝ) := ∑ I : Fin r → Fin 4,
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => ℝ × E) ℝ
    fun i => observerBasis D p (I i)).smulRight
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => ℝ × E) ℝ
        fun i => observerBasis D p (I i))

theorem tensorForm_apply (F G : (ℝ × E) [×r]→L[ℝ] ℝ) : tensorForm D p r F G = pair D p F G := by
  rw [pair,Sequence.Bundle.formPair_apply]
  simp only [tensorForm,sum_apply]
  exact Finset.sum_congr rfl fun I _ => mul_comm _ _

/-- The length of a spatial tensor with one angular slot. -/
theorem angular_size (F : planeAt θ →L[ℝ] (ℝ × E) [×r]→L[ℝ] ℝ)
    (b : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) :
    length₁ (tensorForm D p r) F = √(∑ a, size D p (F (b a)) ^ 2) := by
  rw [length₁_basis _ _ b]
  simp only [tensorForm_apply,pair_self]

/-- The length of a spatial tensor with two angular slots. -/
theorem angular_size₂ (F : planeAt θ →L[ℝ] planeAt θ →L[ℝ] (ℝ × E) [×r]→L[ℝ] ℝ)
    (b : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) :
    length₂ (tensorForm D p r) F = √(∑ a, ∑ c, size D p (F (b a) (b c)) ^ 2) := by
  rw [length₂_basis _ _ b]
  simp only [tensorForm_apply,pair_self]

end Curvature.Optical.PhaseSlab
