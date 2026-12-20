import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Round angles, chords and parametrized great circles

Part 12, Lemma 81.4 (`st:fm116-1:arc`). The arc lies in the span of the
starting point and a chosen unit tangent vector. If the orthogonal residual
vanishes, the construction also handles antipodes and coincident endpoints.
-/

open Metric Real NormedSpace Module
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace Curvature.Angular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "S" => sphere (0 : E) 1

/-- The round distance of two unit vectors, in radians. -/
def roundAngle (x y : S) : ℝ := arccos ⟪(x : E), (y : E)⟫

theorem roundAngle_mem (x y : S) : roundAngle x y ∈ Set.Icc (0 : ℝ) π :=
  ⟨arccos_nonneg _, arccos_le_pi _⟩

theorem abs_inner_unit_le (x y : S) : |⟪(x : E), (y : E)⟫| ≤ 1 := by
  simpa using abs_real_inner_le_norm (x : E) (y : E)

theorem roundAngle_comm (x y : S) : roundAngle x y = roundAngle y x := by
  unfold roundAngle
  rw [real_inner_comm]

@[simp] theorem roundAngle_self (x : S) : roundAngle x x = 0 := by
  simp [roundAngle]

@[simp] theorem roundAngle_neg (x : S) : roundAngle x (-x) = π := by
  simp [roundAngle]

theorem roundAngle_triangle (x y z : S) :
    roundAngle x z ≤ roundAngle x y + roundAngle y z := by
  simpa [roundAngle, InnerProductGeometry.angle] using
    InnerProductGeometry.angle_le_angle_add_angle (x : E) (y : E) (z : E)

theorem cos_roundAngle (x y : S) : cos (roundAngle x y) = ⟪(x : E), (y : E)⟫ :=
  let h := abs_le.mp (abs_inner_unit_le x y)
  cos_arccos h.1 h.2

theorem chord_eq (x y : S) : ‖(x : E) - (y : E)‖ = 2 * sin (roundAngle x y / 2) := by
  obtain ⟨h0, hπ⟩ := roundAngle_mem x y
  have hs : 0 ≤ sin (roundAngle x y / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  have ht := cos_two_mul_eq_one_sub (roundAngle x y / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), cos_roundAngle] at ht
  rw [norm_sub_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
  nlinarith

theorem chord_lower (x y : S) : 2 * roundAngle x y / π ≤ ‖(x : E) - (y : E)‖ := by
  obtain ⟨h0, hπ⟩ := roundAngle_mem x y
  rw [chord_eq]
  have h := mul_le_sin (show 0 ≤ roundAngle x y / 2 by linarith) (by linarith)
  rw [div_mul_eq_mul_div, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  rw [mul_div_assoc]
  linarith

/-- Norm of the projection of `x` onto the tangent plane at `y`. -/
theorem tangent_residual_norm (x y : S) :
    ‖(x : E) - ⟪(x : E), (y : E)⟫ • (y : E)‖ = √(1 - ⟪(x : E), (y : E)⟫ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere,
    mul_one, sq_abs]
  ring_nf

theorem exists_arc_direction [Fact (finrank ℝ E = 3)] (x y : S) :
    ∃ v : E, ‖v‖ = 1 ∧ ⟪(x : E), v⟫ = 0 ∧
      cos (roundAngle x y) • (x : E) + sin (roundAngle x y) • v = (y : E) := by
  let w := (y : E) - ⟪(x : E), (y : E)⟫ • (x : E)
  have hw : sin (roundAngle x y) = ‖w‖ := by
    rw [roundAngle_comm, roundAngle, sin_arccos, ← tangent_residual_norm, real_inner_comm]
  have ho : ⟪(x : E), w⟫ = 0 := by
    simp [w, inner_sub_right, real_inner_smul_right]
  have hunit : ∃ v : E, ‖v‖ = 1 ∧ ⟪(x : E), v⟫ = 0 ∧ ‖w‖ • v = w := by
    by_cases hz : w = 0
    · let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ)
        2 (ne_zero_of_mem_unit_sphere x)
      exact ⟨b 0, b.orthonormal.1 0,
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b 0).2, by simp [hz]⟩
    · exact ⟨NormedSpace.normalize w, norm_normalize hz, by simp [NormedSpace.normalize, real_inner_smul_right, ho],
        norm_smul_normalize w⟩
  obtain ⟨v, hv, horth, he⟩ := hunit
  refine ⟨v, hv, horth, ?_⟩
  rw [cos_roundAngle, hw, he]
  exact add_sub_cancel _ _

private theorem unit_combination {x v : E} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1)
    (ho : ⟪x, v⟫ = 0) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ‖a • x + b • v‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, ho,
    norm_smul, Real.norm_eq_abs, hx, hv] using hab

/-- A great circle on the entire real line. -/
def greatCircle (x : S) (v : E) (hv : ‖v‖ = 1) (ho : ⟪(x : E), v⟫ = 0) (t : ℝ) : S :=
  ⟨cos t • (x : E) + sin t • v, mem_sphere_zero_iff_norm.mpr
    (unit_combination (norm_eq_of_mem_sphere x) hv ho (cos_sq_add_sin_sq t))⟩

theorem greatCircle_smooth (x : S) (v : E) (hv : ‖v‖ = 1) (ho : ⟪(x : E), v⟫ = 0) :
    ContDiff ℝ ∞ (fun t ↦ (greatCircle x v hv ho t : E)) := by
  simp only [greatCircle]
  fun_prop

theorem greatCircle_hasDerivAt (x : S) (v : E) (hv : ‖v‖ = 1) (ho : ⟪(x : E), v⟫ = 0)
    (t : ℝ) : HasDerivAt (fun s ↦ (greatCircle x v hv ho s : E))
      (-sin t • (x : E) + cos t • v) t :=
  ((hasDerivAt_cos t).smul_const (x : E)).add ((hasDerivAt_sin t).smul_const v)

theorem greatCircle_speed (x : S) (v : E) (hv : ‖v‖ = 1) (ho : ⟪(x : E), v⟫ = 0)
    (t : ℝ) : ‖deriv (fun s ↦ (greatCircle x v hv ho s : E)) t‖ = 1 := by
  rw [(greatCircle_hasDerivAt x v hv ho t).deriv]
  exact unit_combination (norm_eq_of_mem_sphere x) hv ho (by simp)

end Curvature.Angular
