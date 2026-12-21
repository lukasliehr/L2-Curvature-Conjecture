import Curvature.Sharp.SingleBlock.Parts.Expansion

/-!
# Spatial integration by parts on a good slice

For Lemma 23.18, the differentiated compact test is integrable
on its own support. For the limit use a single integrable majorant
after summing the derivative slots. The cutoff derivative vanishes
eventually at each point.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Topology
noncomputable section

namespace Curvature.Sharp.SingleBlock
open Sobolev (Gradient axis HasWeakDeriv classicalGradient)
open Heat.Plane.Exhaustion (χ radius)
variable {v H L : X → ℂ} {g V : X → Vec} {d : ℝ}
    (hw : ∀ i, HasWeakDeriv volume ⊤ [axis i] v (fun x => g x i))
    (hV : ContDiff ℝ ∞ V) (hL : ContDiff ℝ ∞ L)

open Parts

theorem slice_parts (hd : 0 ≤ d)
    (hw : ∀ i, HasWeakDeriv volume ⊤ [axis i] v (fun x => g x i))
    (hV : ContDiff ℝ ∞ V) (hL : ContDiff ℝ ∞ L)
    (hdiv : ∀ᵐ x ∂volume, (∑ i : Fin 2, fderiv ℝ V x (axis i) i) = (d:ℂ) * H x)
    (hI : Integrable (fun x => v x * H x * L x) volume)
    (h₁ : Integrable (fun x => ‖v x‖ * ‖V x‖ * ‖L x‖) volume)
    (h₂ : Integrable (fun x => ‖g x‖ * ‖V x‖ * ‖L x‖) volume)
    (h₃ : Integrable (fun x => ‖v x‖ * ‖V x‖ * ‖classicalGradient L x‖) volume) :
    d * ‖∫ x, v x * H x * L x‖ ≤ (∫ x, ‖g x‖ * ‖V x‖ * ‖L x‖) +
      (∫ x, ‖v x‖ * ‖V x‖ * ‖classicalGradient L x‖) := by
  let A (x : X) := (d:ℂ) * (v x * H x * L x)
  let B (x : X) := ‖g x‖ * ‖V x‖ * ‖L x‖ + ‖v x‖ * ‖V x‖ * ‖classicalGradient L x‖
  let W (x : X) := ‖v x‖ * ‖V x‖ * ‖L x‖
  let G (n : ℕ) (x : X) := sumTest v g hV hL n x - A x
  have ha : Integrable A := hI.const_mul _
  have hb : Integrable B := h₂.add h₃
  have hg (n : ℕ) : Integrable (G n) := (test_integral hw hV hL n).1.sub ha
  have hg' (n : ℕ) : (∫ x, G n x) = -(d:ℂ) * ∫ x, v x * H x * L x := by
    unfold G
    rw [integral_sub (test_integral hw hV hL n).1 ha,(test_integral hw hV hL n).2,
      zero_sub,neg_mul]
    exact congrArg Neg.neg (integral_const_mul _ _)
  have ht : ∀ᵐ x ∂volume, Tendsto (fun n => G n x) atTop (𝓝 (cross v g V L x)) := by
    filter_upwards [hdiv] with x hx
    have hr : Tendsto radius atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr.eventually (eventually_gt_atTop ‖x‖)] with n hn
    obtain ⟨he,hz⟩ := Heat.Plane.Exhaustion.plateau hn
    unfold G A
    rw [expansion hV hL n x hx,he]
    simp [boundary,hz]
  obtain ⟨M,hM,hmb⟩ := Heat.Plane.Exhaustion.derivative_bound
  let F (x : X) := (‖A x‖ + B x) + 2*M * W x + ‖A x‖
  have hf : Integrable F := ((ha.norm.add hb).add (h₁.const_mul (2*M))).add ha.norm
  have hbound (n : ℕ) : ∀ᵐ x ∂volume, ‖G n x‖ ≤ F x := by
    filter_upwards [hdiv] with x hx
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rw [expansion hV hL n x hx]
    refine (norm_add_le _ _).trans (add_le_add ?_ (boundary_bound hM n x (hmb n x)))
    rw [norm_mul,Complex.norm_real]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Heat.Plane.Exhaustion.bound n x)).trans
      ((norm_add_le _ _).trans (add_le_add le_rfl (cross_bound x)))
  have he := tendsto_integral_of_dominated_convergence F (fun n => (hg n).1) hf hbound ht
  simp_rw [hg'] at he
  have heq := tendsto_nhds_unique he tendsto_const_nhds
  have hi := norm_integral_le_of_norm_le (f := cross v g V L) hb
    (.of_forall fun x => cross_bound x)
  rw [heq,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg hd] at hi
  rw [← integral_add h₂ h₃]
  exact hi

end Curvature.Sharp.SingleBlock
