import Curvature.Geometry.NormalFoliation.Evolution

/-!
# Christoffel blocks and the acceleration of the normal

For `st:geometry:foliation-christoffel-lemma`, pairing with ∂ₜ and
an arbitrary spatial vector determines each ambient vector. The three
identities below keep both the time and spatial outputs in one vector.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.NormalFoliation
open Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem space_smul (r : ℝ) (u : E) : space (r • u) = r • space u :=
  (spaceL E).map_smul r u

theorem space_neg (u : E) : space (-u) = -space u := (spaceL E).map_neg u

namespace Block

variable [FiniteDimensional ℝ E] {U : Set (ℝ × E)} {n : ℝ × E → ℝ}
    {h : ℝ × E → Form E} {g : ℝ × E → Form (ℝ × E)} {z : ℝ × E}
    (B : Block U n h g)
include B

theorem gamma_time_time (hz : z ∈ U) :
    christoffel g z (time E) (time E) =
      fderiv ℝ n z (time E) • normal n z + n z • space (grad h n z) := by
  apply B.pair_ext hz
  · rw [B.ambient.christoffel_lower hz,B.d_time_time hz]
    simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,B.normal_time hz,B.space_time hz]
    ring
  · intro v
    rw [B.ambient.christoffel_lower hz,B.d_time_space hz,B.d_time_time hz]
    simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,
      B.orthogonal hz,B.space_space hz,B.grad_lower hz]
    ring

theorem gamma_time_space (hz : z ∈ U) (v : E) :
    christoffel g z (time E) (space v) =
      fderiv ℝ n z (space v) • normal n z - n z • space (shape h (k n g) z v) := by
  apply B.pair_ext hz
  · rw [B.ambient.christoffel_lower hz,B.d_space_time hz,B.d_time_time hz,B.d_time_space hz]
    simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,B.normal_time hz,B.space_time hz]
    ring
  · intro w
    rw [B.ambient.christoffel_symm hz,B.mixed_lower hz]
    simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,
      B.orthogonal hz,B.space_space hz,B.shape_lower hz]
    ring

theorem spatial_lower (hz : z ∈ U) (u v w : E) :
    h z (sliceGamma h z u v) w = 1/2 * (fderiv ℝ h z (space u) v w +
      fderiv ℝ h z (space v) u w - fderiv ℝ h z (space w) u v) := by
  have he := (B.slice_metric z.1).christoffel_lower (x := z.2) hz u v w
  rw [slice_derivative (B.dh hz)] at he
  exact he

theorem gamma_space_space (hz : z ∈ U) (u v : E) :
    christoffel g z (space u) (space v) =
      space (sliceGamma h z u v) - k n g z u v • normal n z := by
  apply B.pair_ext hz
  · rw [B.ambient.christoffel_lower hz,B.d_space_time hz,B.d_space_time hz,
      B.d_space_space hz,B.metric_evolution hz]
    simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,B.normal_time hz,B.space_time hz]
    ring
  · intro w
    rw [B.ambient.christoffel_lower hz,B.d_space_space hz,B.d_space_space hz,B.d_space_space hz]
    simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,
      B.orthogonal hz,B.space_space hz,B.spatial_lower hz]
    ring

theorem normalD_eq (hz : z ∈ U) (u : E) :
    normalD n g z u = -space (shape h (k n g) z u) := by
  have he := B.derivative_time hz (space u)
  rw [← normalD_apply, B.ambient.christoffel_symm hz, B.gamma_time_space hz,
    sub_eq_add_neg, ← smul_neg, add_right_inj] at he
  exact smul_right_injective _ (B.positive _ hz).ne' he.symm

theorem time_normal (hz : z ∈ U) :
    fderiv ℝ (normal n) z (time E) + christoffel g z (time E) (normal n z) =
      space (grad h n z) := by
  have he := B.derivative_time hz (time E)
  rw [B.gamma_time_time hz, add_right_inj] at he
  exact smul_right_injective _ (B.positive _ hz).ne' he.symm

theorem acceleration (hz : z ∈ U) :
    fderiv ℝ (normal n) z (normal n z) + christoffel g z (normal n z) (normal n z) =
      space ((n z)⁻¹ • grad h n z) := by
  rw [space_smul,← B.time_normal hz,smul_add,← map_smul (fderiv ℝ (normal n) z),
    ← smul_apply,← map_smul (christoffel g z)]
  rfl

theorem acceleration_log (hz : z ∈ U) :
    fderiv ℝ (normal n) z (normal n z) + christoffel g z (normal n z) (normal n z) =
      space (grad h (Real.log ∘ n) z) := by
  rw [B.acceleration hz, B.grad_log hz]

end Block
end Curvature.NormalFoliation
