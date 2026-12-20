import Curvature.Angular.Arc.Differential
import Curvature.Angular.Arc.Minimal

/-!
# Shortest round arcs

Part 12, Lemma 81.4 (`st:fm116-1:arc`). The length-minimizing inequality for
all finite concatenations is `PiecewiseC1.minimality`. Both parametrizations
below extend smoothly to all real parameters, so the differential integral
does not depend on one-sided endpoint conventions.
-/

open Metric Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Curvature.Angular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (finrank ℝ E = 2 + 1)]
local notation "S" => sphere (0 : E) 1

/-- A unit-speed great circle restricted to the interval of length equal
to the round angle. When the angle is zero this interval is a singleton. -/
theorem exists_unit_arc (x y : S) :
    ∃ c : ℝ → S, c 0 = x ∧ c (roundAngle x y) = y ∧
      ContDiff ℝ ∞ (fun t ↦ (c t : E)) ∧
      (∀ t, ‖deriv (fun s ↦ (c s : E)) t‖ = 1) ∧
      roundLength c 0 (roundAngle x y) = roundAngle x y := by
  obtain ⟨v, hv, ho, he⟩ := exists_arc_direction x y
  refine ⟨greatCircle x v hv ho, Subtype.ext (by simp [greatCircle]), Subtype.ext he,
    greatCircle_smooth x v hv ho, greatCircle_speed x v hv ho, ?_⟩
  simp only [roundLength, greatCircle_speed, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_one]

/-- Shortest arc on the unit interval. Its speed is the angle, including
the constant path at coincident endpoints and speed π for antipodes. -/
theorem exists_shortest_arc (x y : S) :
    ∃ c : ℝ → S, c 0 = x ∧ c 1 = y ∧
      ContDiff ℝ ∞ (fun t ↦ (c t : E)) ∧
      (∀ t, ‖deriv (fun s ↦ (c s : E)) t‖ = roundAngle x y) ∧
      roundLength c 0 1 = roundAngle x y ∧
      (x = y → ∀ t, c t = x) := by
  obtain ⟨a, ha, hb, hs, hv, _⟩ := exists_unit_arc x y
  let c := fun t ↦ a (roundAngle x y * t)
  have hc : ContDiff ℝ ∞ (fun t ↦ (c t : E)) :=
    hs.comp (contDiff_const.mul contDiff_id)
  have hspeed (t : ℝ) : ‖deriv (fun s ↦ (c s : E)) t‖ = roundAngle x y := by
    have h := (hs.differentiable (by simp) (roundAngle x y * t)).hasDerivAt.scomp t
      ((hasDerivAt_id' t).const_mul (roundAngle x y))
    rw [show deriv (fun s ↦ (c s : E)) t = _ from h.deriv, norm_smul, hv, mul_one,
      mul_one, Real.norm_of_nonneg (roundAngle_mem x y).1]
  refine ⟨c, by simp [c, ha], by simp [c, hb], hc, hspeed, ?_, ?_⟩
  · simp [roundLength, hspeed]
  · rintro rfl t
    simp [c, ha]

/-- The same path realizes equality in the lower bound against every
piecewise C¹ joining curve, on an arbitrary parameter interval. -/
theorem shortest_arc_minimizes (x y : S) :
    ∃ c : ℝ → S, c 0 = x ∧ c 1 = y ∧ ContDiff ℝ ∞ (fun t ↦ (c t : E)) ∧
      roundLength c 0 1 = roundAngle x y ∧
      ∀ (d : ℝ → S) (a b : ℝ), PiecewiseC1 d a b → d a = x → d b = y →
        roundLength c 0 1 ≤ roundLength d a b := by
  obtain ⟨c, ha, hb, hs, _, hl, _⟩ := exists_shortest_arc x y
  refine ⟨c, ha, hb, hs, hl, fun d a b hd hda hdb ↦ ?_⟩
  rw [hl, ← hda, ← hdb]
  exact hd.minimality.2

/-- Endpoint formula on a shortest arc for every C¹ sphere map to a
finite-dimensional normed space. The arc is chosen before the map. -/
theorem shortest_arc_integral (x y : S) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] :
    ∃ c : ℝ → S, c 0 = x ∧ c 1 = y ∧ ContDiff ℝ ∞ (fun t ↦ (c t : E)) ∧
      roundLength c 0 1 = roundAngle x y ∧ (x = y → ∀ t, c t = x) ∧
      ∀ f : S → F, ContMDiff (𝓡 2) 𝓘(ℝ, F) 1 f →
        (∫ t in (0 : ℝ)..1, (mfderiv (𝓡 2) 𝓘(ℝ, F) f (c t) (sphereVelocity c t) : F)) =
        f y - f x := by
  letI := FiniteDimensional.complete ℝ F
  obtain ⟨c, ha, hb, hs, _, hl, hconst⟩ := exists_shortest_arc x y
  refine ⟨c, ha, hb, hs, hl, hconst, fun f hf ↦ ?_⟩
  rw [integral_sphere_differential (sphere_curve_contMDiff (hs.of_le (by simp))) hf, hb, ha]

end Curvature.Angular
