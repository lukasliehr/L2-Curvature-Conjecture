import Curvature.Hilbert.Implicit.Domain
import Curvature.Hilbert.Limits

/-!
# Existence and stability of the implicit solution

Step 1 of Theorem 6.16 (`st:hilbert-a:implicit-ball`). The fixed point
can lie on the boundary of the closed ball.
-/

open Metric Set
open scoped ContDiff NNReal

noncomputable section

namespace Curvature.Hilbert.ImplicitBall

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : Domain X Y → Z} {L : Y ≃L[ℝ] Z} {P : Set X} {c : Y} {R q : ℝ}
    {k : ℕ∞ω} {M : ℕ → ℝ} {x x' : X} {y y' : Y}

def step (F : Domain X Y → Z) (L : Y ≃L[ℝ] Z) (x : X) (y : Y) : Y :=
  y - L.symm (F (pair x y))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem fixed_iff : step F L x y = y ↔ F (pair x y) = 0 := by
  simp [step]

private theorem normTriangle {V : Type*} [NormedAddCommGroup V] (a b c : V) :
    ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  simpa only [dist_eq_norm] using dist_triangle a b c

namespace Bounds

variable (h : Bounds F L P c R q k M)
include h

theorem contraction_bound (hx : x ∈ P) (hy : y ∈ closedBall c R) (hy' : y' ∈ closedBall c R) :
    ‖step F L x y - step F L x y'‖ ≤ q * ‖y - y'‖ := by
  refine (convex_closedBall c R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := step F L x) (f' := fun t =>
      ContinuousLinearMap.id ℝ Y - L.symm.toContinuousLinearMap.comp (Dy F x t))
    (fun t ht => ?_) (h.near x hx) hy' hy
  exact ((hasFDerivAt_id (𝕜 := ℝ) t).sub (L.symm.toContinuousLinearMap.hasFDerivAt.comp t
    (((h.smooth x hx t ht).differentiableAt h.order_ne).hasFDerivAt.comp t
      (vertical_derivative x t)))).hasFDerivWithinAt

theorem step_maps (hx : x ∈ P) :
    MapsTo (step F L x) (closedBall c R) (closedBall c R) := by
  intro t ht
  have ht' := mem_closedBall.mp ht
  rw [dist_eq_norm] at ht'
  rw [mem_closedBall, dist_eq_norm]
  calc
    _ ≤ ‖step F L x t - step F L x c‖ + ‖step F L x c - c‖ := normTriangle _ _ _
    _ ≤ q * R + (1 - q) * R := by
      refine add_le_add ((h.contraction_bound hx ht (mem_closedBall_self h.positive.le)).trans
        (mul_le_mul_of_nonneg_left ht' h.nonneg)) ?_
      simpa [step] using h.centre x hx
    _ = _ := by ring

theorem unique_root [CompleteSpace Y] (hx : x ∈ P) :
    ∃! y, y ∈ closedBall c R ∧ F (pair x y) = 0 := by
  let T : closedBall c R → closedBall c R :=
    fun t => ⟨step F L x t, h.step_maps hx t.property⟩
  let q' : ℝ≥0 := ⟨q, h.nonneg⟩
  have hl : LipschitzWith q' T := by
    refine LipschitzWith.of_dist_le_mul fun t u => ?_
    change dist (step F L x t) (step F L x u) ≤ q * dist (t : Y) u
    rw [dist_eq_norm, dist_eq_norm]
    exact h.contraction_bound hx t.property u.property
  obtain ⟨t, ht, hu, _⟩ := Hilbert.contraction isClosed_closedBall
    ⟨c, mem_closedBall_self h.positive.le⟩ (show q' < 1 from h.small) hl
  refine ⟨t, ⟨t.property, fixed_iff.mp (congrArg Subtype.val ht)⟩, ?_⟩
  rintro y ⟨hy, hfy⟩
  exact congrArg Subtype.val (hu ⟨y, hy⟩ (Subtype.ext (fixed_iff.mpr hfy)))

theorem parameter_bound (hx : x ∈ P) (hx' : x' ∈ P) (hy : y ∈ closedBall c R) :
    ‖step F L x y - step F L x' y‖ ≤ ‖L.symm.toContinuousLinearMap‖ * M 1 * ‖x - x'‖ := by
  have hu : ‖F (pair x y) - F (pair x' y)‖ ≤ M 1 * ‖x - x'‖ :=
    h.convexP.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun t => F (pair t y)) (f' := fun t => Dx F t y)
      (fun t ht => (((h.smooth t ht y hy).differentiableAt h.order_ne).hasFDerivAt.comp t
        (horizontal_derivative t y)).hasFDerivWithinAt)
      (fun _ ht => h.dx_le ht hy) hx' hx
  rw [step, step, sub_sub_sub_cancel_left, norm_sub_rev, ← map_sub, mul_assoc]
  exact (L.symm.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hu (norm_nonneg _))

theorem stability (hx : x ∈ P) (hx' : x' ∈ P) (hy : y ∈ closedBall c R)
    (hy' : y' ∈ closedBall c R) (hz : F (pair x y) = 0) (hz' : F (pair x' y') = 0) :
    ‖y - y'‖ ≤ K L q * M 1 * ‖x - x'‖ := by
  have h₁ := (normTriangle (step F L x y) (step F L x y') (step F L x' y')).trans
    (add_le_add (h.contraction_bound hx hy hy') (h.parameter_bound hx hx' hy'))
  rw [fixed_iff.mpr hz, fixed_iff.mpr hz'] at h₁
  rw [K, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr h.small)]
  linarith

end Bounds

end Curvature.Hilbert.ImplicitBall
