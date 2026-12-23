import Curvature.Angular.Sphere
import Curvature.Initial.CapArea

/-!
# Area and packing for chordal balls

Lemma `st:fm136-1:cap-packing`. A chordal ball of radius a has the area `π min(a,2)²`. For an
a-separated set the open balls of radius `a/2` about its points are disjoint, and those with centres
within D of x lie in the ball of radius `D + a/2` about x. The quotients of the areas bound the
numbers of points.
-/

open MeasureTheory Metric Set
open scoped ENNReal
noncomputable section

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Real (pi_pos)

local notation "σ" => Angular.σ
local notation "π" => Real.pi

/-- The area of finitely many disjoint balls of radius `a/2` with centres in an a-separated set. -/
theorem separated_area {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) {E : Finset Sphere}
    (hE : ∀ ν ∈ E, ∀ ν' ∈ E, ν ≠ ν' → a ≤ ‖(ν : Space) - ν'‖) {Q : Set Sphere}
    (hQ : ∀ ν ∈ E, ball ν (a/2) ⊆ Q) {A : ℝ} (hA : 0 ≤ A) (h : σ Q ≤ ENNReal.ofReal (π * A)) :
    (E.card : ℝ) ≤ 4 * A / a^2 := by
  have h1 (ν : Sphere) : σ (ball ν (a/2)) = ENNReal.ofReal (π * (a/2)^2) := by
    rw [(Initial.CapArea.caps ν (by linarith : 0 ≤ a/2)).1,min_eq_left (by linarith)]
  have hd : (E : Set Sphere).PairwiseDisjoint fun ν => ball ν (a/2) := fun ν hν ν' hν' hn => by
    refine ball_disjoint_ball ?_
    rw [Subtype.dist_eq,dist_eq_norm,add_halves]
    exact hE ν hν ν' hν' hn
  have h2 := measure_biUnion_finset (μ := σ) hd fun ν _ => measurableSet_ball
  simp only [h1,Finset.sum_const,nsmul_eq_mul] at h2
  have h3 : ENNReal.ofReal (E.card * (π * (a/2)^2)) ≤ ENNReal.ofReal (π * A) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,← h2]
    exact (measure_mono (iUnion₂_subset hQ)).trans h
  have h4 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg pi_pos.le hA)).mp h3
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ pi_pos
  linarith

/-- Lemma `st:fm136-1:cap-packing`. The areas of the open and closed chordal balls, the number of
points of an a-separated set, and the number of its points within the distance D of x. -/
theorem cap_packing :
    (∀ (x : Sphere) (a : ℝ), 0 < a → σ (ball x a) = ENNReal.ofReal (π * min a 2 ^ 2) ∧
      σ (closedBall x a) = ENNReal.ofReal (π * min a 2 ^ 2)) ∧
    ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ E : Finset Sphere,
      (∀ ν ∈ E, ∀ ν' ∈ E, ν ≠ ν' → a ≤ ‖(ν : Space) - ν'‖) →
        (E.card : ℝ) ≤ 16 * (a^2)⁻¹ ∧ ∀ (x : Sphere) (D : ℝ), 0 ≤ D →
          ((E.filter fun ν : Sphere => ‖(ν : Space) - x‖ ≤ D).card : ℝ) ≤ (1 + 2*D/a)^2 := by
  refine ⟨fun x a ha => Initial.CapArea.caps x ha.le,fun a ha ha' E hE => ⟨?_,fun x D hD => ?_⟩⟩
  · refine (separated_area ha ha' hE (fun ν _ => subset_univ _) (A := 4) (by norm_num) ?_).trans_eq
      (by ring)
    rw [Angular.sphere_mass_ennreal,mul_comm]
  · have h0 : 0 ≤ D + a/2 := by linarith
    refine (separated_area ha ha' (E := E.filter fun ν : Sphere => ‖(ν : Space) - x‖ ≤ D)
      (Q := ball x (D + a/2)) (A := (D + a/2)^2) (fun ν hν ν' hν' => hE ν
        (Finset.mem_filter.mp hν).1 ν' (Finset.mem_filter.mp hν').1) (fun ν hν => ?_)
          (sq_nonneg _) ?_).trans_eq ?_
    · refine ball_subset_ball' ?_
      rw [Subtype.dist_eq,dist_eq_norm]
      linarith [(Finset.mem_filter.mp hν).2]
    · rw [(Initial.CapArea.caps x h0).1]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ pi_pos.le)
      exact pow_le_pow_left₀ (le_min h0 zero_le_two) (min_le_left _ _) 2
    · field_simp
      ring

end Curvature.Aggregation
