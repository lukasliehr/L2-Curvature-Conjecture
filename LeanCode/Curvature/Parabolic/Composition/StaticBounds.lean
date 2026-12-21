import Curvature.Parabolic.Composition.Static

/-!
# Exact radii in the substitution estimates

Pass through a slightly larger ball in both norms. The finite
number of derivative words permits a simultaneous enlargement
with arbitrarily small loss in the coefficient bound.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology ContDiff SchwartzMap
noncomputable section

namespace Curvature.Parabolic.Composition
open Sobolev (Domain axis directional coordinateDirections MultiIndex)

open Sobolev (Hs)
open Sobolev.Product (size H4 four_gt uniform)
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

namespace Static
variable {G : X × Z → ℝ} {y₀ y₁ : X} {r : ℝ} (h : Static G y₀ y₁ r)
    {ρ A R : ℝ} {q p : H4 Z}

private theorem close_bound {x c : ℝ} (h : ∀ δ > (0:ℝ),
    x ≤ cost (A+δ) r (R+δ) * c) : x ≤ cost A r R * c := by
  let f (δ : ℝ) := cost (A+δ) r (R+δ) * c
  have hc : Continuous f := by unfold f cost; fun_prop
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (cost A r R * c)) := by
    simpa only [ContinuousWithinAt,f,add_zero] using hc.continuousWithinAt (x := 0) (s := Ioi 0)
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun δ hδ => h δ hδ)

include h in
theorem enlarge {n : ℕ} (hA : Bound G n ρ A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ σ > ρ, Bound G n σ (A+δ) := by
  have he := hA.increase h.smooth h.exterior h.outside hδ
  exact (eventually_mem_nhdsWithin.and (he.filter_mono nhdsWithin_le_nhds) :
    ∀ᶠ σ in 𝓝[>] ρ, σ ∈ Ioi ρ ∧ Bound G n σ (A+δ)).exists

theorem estimate_bound (hρ : 0 < ρ) (hR : 0 < R) (hA : 0 ≤ A) (hb : Bound G 4 ρ A)
    (hqρ : ∀ x, ‖rep q x‖ ≤ ρ) (hqR : ‖q‖ ≤ R) :
    ‖h.value q‖ ≤ cost A r R := by
  suffices hh : ‖h.value q‖ ≤ cost A r R * 1 by simpa using hh
  refine close_bound fun δ hδ => ?_
  obtain ⟨σ,hσ,hh⟩ := h.enlarge hb hδ
  rw [mul_one]
  exact h.open_bound (hρ.trans hσ) (by positivity) (by positivity) hh
    ((sup_bound hqρ).trans_lt hσ) (hqR.trans_lt (lt_add_of_pos_right _ hδ))

theorem difference_bound (hρ : 0 < ρ) (hR : 0 < R) (hA : 0 ≤ A) (hb : Bound G 5 ρ A)
    (hqρ : ∀ x, ‖rep q x‖ ≤ ρ) (hqR : ‖q‖ ≤ R)
    (hpρ : ∀ x, ‖rep p x‖ ≤ ρ) (hpR : ‖p‖ ≤ R) :
    ‖h.value q - h.value p‖ ≤ cost A r R * ‖q-p‖ := by
  refine close_bound fun δ hδ => ?_
  obtain ⟨σ,hσ,hh⟩ := h.enlarge hb hδ
  exact h.open_difference (hρ.trans hσ) (by positivity) (by positivity) hh
    ((sup_bound hqρ).trans_lt hσ) (hqR.trans_lt (lt_add_of_pos_right _ hδ))
    ((sup_bound hpρ).trans_lt hσ) (hpR.trans_lt (lt_add_of_pos_right _ hδ))

theorem estimate (hρ : 0 < ρ) (hR : 0 < R)
    (hqρ : ∀ x, ‖rep q x‖ ≤ ρ) (hqR : ‖q‖ ≤ R) :
    ‖h.value q‖ ≤ Compact.C * (Γ G 5 ρ).toReal * (1+r) * (1+R)^4 :=
  h.estimate_bound hρ hR ENNReal.toReal_nonneg
    ((bound_gamma h.smooth h.exterior h.outside 5 ρ).mono (by decide)) hqρ hqR

theorem difference (hρ : 0 < ρ) (hR : 0 < R)
    (hqρ : ∀ x, ‖rep q x‖ ≤ ρ) (hqR : ‖q‖ ≤ R)
    (hpρ : ∀ x, ‖rep p x‖ ≤ ρ) (hpR : ‖p‖ ≤ R) :
    ‖h.value q - h.value p‖ ≤ Compact.C * (Γ G 5 ρ).toReal * (1+r) * (1+R)^4 * ‖q-p‖ :=
  h.difference_bound hρ hR ENNReal.toReal_nonneg
    (bound_gamma h.smooth h.exterior h.outside 5 ρ) hqρ hqR hpρ hpR

end Static
end Curvature.Parabolic.Composition
