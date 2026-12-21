import Curvature.Restart.SmoothNorms
import Curvature.Harmonic.Finish.Coefficient.Norms
import Curvature.Restart.WeightedExterior.Basic
import Curvature.Weighted.Elliptic.Connection.Matrix

/-!
# Coordinate coefficient bounds on the exterior

Use the operator norm of the inverse metric before returning to
the full matrix and ordered array norms of Lemma 133.11.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Extension.Ball.Density (D₁ D₂)
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem part_le (f : X → E) (x : X) (i : Idx) : ‖part i f x‖ ≤ ‖D 1 f x‖ :=
  PiLp.norm_apply_le (D 1 f x) ![i]

theorem second_le (f : X → E) (x : X) (i j : Idx) :
    ‖part i (part j f) x‖ ≤ ‖D 2 f x‖ :=
  PiLp.norm_apply_le (D 2 f x) ![i,j]

theorem D_one (f : X → E) (x : X) : ‖D 1 f x‖ = ‖D₁ f x‖ :=
  Harmonic.Finish.classical_first f x

theorem entry_le (A : Mat) (i j : Idx) : |A i j| ≤ ‖A‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs,frobenius_norm_sq]
  exact (Finset.single_le_sum (f := fun k => A i k ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun l => ∑ k, A l k ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

variable {R Λ M : ℝ} {g k : X → Mat} {n m : X → ℝ} {x : X}

namespace Slice
variable (h : Slice R Λ M g k n)
include h


theorem pointwise (hx : x ∈ exterior R) : u g k x + v n x ≤ M := by
  have hc : ContinuousOn (u g k + v n) (exterior R) :=
    (((D_continuous h.g_smooth 1).norm.add h.k_smooth.continuousOn.norm).add
      (D_continuous h.n_smooth 1).norm)
  have he := Harmonic.continuous_bound (exterior R).isOpen hc (zero_le_one.trans h.one)
    (le_add_self.trans h.size) hx
  exact (Real.le_norm_self _).trans he

theorem metric₂ : RicciCoordinates.Metric₂ g (exterior R) :=
  ⟨(exterior R).isOpen,h.g_smooth.of_le (by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2),h.metric.symmetric,
    fun x hx => (h.metric.positive x hx).det_pos.ne'⟩

theorem inv_operator (hx : x ∈ exterior R) : ‖euclideanOperator (g x)⁻¹‖ ≤ Λ := by
  have hp := zero_lt_one.trans_le h.metric.lower
  refine ContinuousLinearMap.opNorm_le_bound _ hp.le fun z => ?_
  let y := euclideanOperator (g x)⁻¹ z
  have he : euclideanOperator (g x) y = z := by
    unfold y
    rw [← euclideanOperator_mul,Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (h.metric₂.inv x hx)),euclideanOperator_one]
  have h₀ := (h.metric.bounds x hx y).1
  rw [matrix_form_inner] at h₀
  change Λ⁻¹ * ‖y‖^2 ≤ ⟪y,euclideanOperator (g x) y⟫ at h₀
  rw [he] at h₀
  by_cases hy : y = 0
  · change ‖y‖ ≤ _
    rw [hy,norm_zero]
    positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hy)
  have ht := (inv_mul_le_iff₀ hp).mp (h₀.trans (real_inner_le_norm y z))
  change ‖y‖ * ‖y‖ ≤ ‖y‖ * (Λ * ‖z‖)
  rw [← sq,mul_left_comm]
  exact ht

theorem inv_le (hx : x ∈ exterior R) (i j : Idx) : |(g x)⁻¹ i j| ≤ Λ := by
  have h₀ := (euclideanOperator (g x)⁻¹).le_of_opNorm_le (h.inv_operator hx) (Sobolev.axis j)
  rw [Sobolev.norm_axis,mul_one] at h₀
  have he := (PiLp.norm_apply_le _ i).trans h₀
  change ‖((g x)⁻¹ *ᵥ Pi.single j 1) i‖ ≤ Λ at he
  rwa [Matrix.mulVec_single_one,Real.norm_eq_abs] at he

set_option maxHeartbeats 850000 in
theorem inverse_part_le (hx : x ∈ exterior R) (r i j : Idx) :
    |part r (fun y => (g y)⁻¹ i j) x| ≤ Λ^2 * ‖D 1 g x‖ := by
  rw [RicciCoordinates.part_coord (h.metric₂.inverse_diff hx),h.metric₂.inverse_part hx,
    RicciCoordinates.D]
  refine (entry_le _ _ _).trans ?_
  rw [norm_neg,sq,mul_assoc Λ]
  have hm := (elliptic_matrix_bounds (h.metric.symmetric x hx) h.metric.lower
    (h.metric.bounds x hx)).2.2
  have hΛ := zero_le_one.trans h.metric.lower
  have h₀ := (hm (part r g x)).2.1
  have h₁ := (hm ((g x)⁻¹ * part r g x)).2.2
  exact h₁.trans (mul_le_mul_of_nonneg_left (h₀.trans
    (mul_le_mul_of_nonneg_left (part_le g x r) hΛ)) hΛ)

theorem gamma_le (hx : x ∈ exterior R) (l i j : Idx) :
    |Γ g l i j x| ≤ 3/2 * Λ * ‖D 1 g x‖ := by
  rw [D_one]
  have hh := Weighted.Elliptic.symbols_bound g x (zero_le_one.trans h.metric.lower)
    (h.inv_operator hx)
  exact (entry_le (Harmonic.Buffered.symbols g x i) j l).trans ((PiLp.norm_apply_le _ i).trans hh)

end Slice
end Curvature.Restart.Exterior
