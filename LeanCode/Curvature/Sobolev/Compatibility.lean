import Curvature.Sobolev.OrderZero
import Curvature.Sobolev.Seminorm
import Curvature.Sobolev.Duality

/-!
# Compatibility of physical classes, frequency representatives and test actions

These bridges for `st:fourier:Hs-def` and `sc:fourier:hilbert-spaces`
identify the action on the same representatives at every order, including
the order-zero boundary. The equivalence with duality uses a reflected
test in the scalar case.
-/

noncomputable section

open MeasureTheory FourierTransform
open scoped SchwartzMap Real

namespace Curvature.Sobolev.Hs

variable {s r : ℝ} {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem frequency_add (u v : Hs s d E) :
    (u + v).frequency =ᵐ[volume] u.frequency + v.frequency := by
  filter_upwards [Lp.coeFn_add u.stored v.stored] with ξ h
  change weight ξ ^ (-s) • (u.stored + v.stored) ξ = _
  rw [h, Pi.add_apply, smul_add]
  rfl

theorem frequency_smul (c : ℂ) (u : Hs s d E) :
    (c • u).frequency =ᵐ[volume] c • u.frequency := by
  filter_upwards [Lp.coeFn_smul c u.stored] with ξ h
  change weight ξ ^ (-s) • (c • u.stored) ξ = _
  rw [h, Pi.smul_apply, smul_comm]
  rfl

theorem pairing_ofSchwartz (s : ℝ) (φ ψ : 𝓢(Domain d, E)) :
    pairing ℂ (ofSchwartz s φ) (ofSchwartz s ψ) =
      ∫ ξ, weight ξ ^ (2 * s) • pairing ℂ (𝓕 φ ξ) (𝓕 ψ ξ) := by
  rw [pairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [frequency_ofSchwartz s φ, frequency_ofSchwartz s ψ] with ξ hφ hψ
  rw [hφ, hψ]

theorem integrable_pairing_ofSchwartz (s : ℝ) (φ ψ : 𝓢(Domain d, E)) :
    Integrable fun ξ ↦ weight ξ ^ (2 * s) • pairing ℂ (𝓕 φ ξ) (𝓕 ψ ξ) := by
  refine (integrable_weighted_pair (ofSchwartz s φ) (ofSchwartz s ψ)).congr ?_
  filter_upwards [frequency_ofSchwartz s φ, frequency_ofSchwartz s ψ] with ξ hφ hψ
  rw [hφ, hψ]

theorem integrable_norm_sq_ofSchwartz (s : ℝ) (φ : 𝓢(Domain d, E)) :
    Integrable fun ξ ↦ weight ξ ^ (2 * s) * ‖𝓕 φ ξ‖ ^ 2 := by
  refine (integrable_weighted_sq (ofSchwartz s φ)).congr ?_
  filter_upwards [frequency_ofSchwartz s φ] with ξ hφ using by rw [hφ]

theorem norm_ofSchwartz_mono (hrs : r ≤ s) (φ : 𝓢(Domain d, E)) :
    ‖ofSchwartz r φ‖ ≤ ‖ofSchwartz s φ‖ := by
  rw [← lower_ofSchwartz hrs]
  exact norm_lower_le hrs _

variable [CompleteSpace E]

theorem lower_unique (hrs : r ≤ s) (T : Hs s d E →L[ℂ] Hs r d E)
    (ht : ∀ φ : 𝓢(Domain d, E), T (ofSchwartz s φ) = ofSchwartz r φ) :
    T = lower hrs :=
  DFunLike.coe_injective ((dense_ofSchwartz s).equalizer T.continuous (lower hrs).continuous
    (funext fun φ ↦ (ht φ).trans (lower_ofSchwartz hrs φ).symm))

theorem action_of_representative (u : Hs s d E) {h : Domain d → E}
    (hu : u.frequency =ᵐ[volume] h) (φ : 𝓢(Domain d, ℂ)) :
    action s u φ = ∫ ξ, 𝓕 φ (-ξ) • h ξ := by
  rw [action_integral]
  apply integral_congr_ae
  filter_upwards [hu] with ξ hξ using by rw [hξ]

theorem action_lower (hrs : r ≤ s) (u : Hs s d E) :
    action r (lower hrs u) = action s u := by
  ext φ
  rw [action_of_representative _ (frequency_lower hrs u), action_integral]

/-- At every nonnegative order the test action is integration against
the physical field without conjugation. -/
theorem action_physical (hs : 0 ≤ s) (u : Hs s d E) (φ : 𝓢(Domain d, ℂ)) :
    action s u φ = ∫ x, φ x • physical hs u x := by
  rw [← action_lower hs, action_zero]
  rfl

theorem action_ofSchwartz (s : ℝ) (u : 𝓢(Domain d, E)) (φ : 𝓢(Domain d, ℂ)) :
    action s (ofSchwartz s u) φ = ∫ x, φ x • u x := by
  have he : action s (ofSchwartz s u) φ = action 0 (ofSchwartz 0 u) φ := by
    rw [action_of_representative _ (frequency_ofSchwartz s u),
      action_of_representative _ (frequency_ofSchwartz 0 u)]
  rw [he, action_physical le_rfl, physical_ofSchwartz]
  apply integral_congr_ae
  filter_upwards [u.coeFn_toLp 2] with x hx using by rw [hx]

/-- The order-paired bound, with both constants and the coordinate
seminorms displayed in the form of Proposition 4.26 (c). -/
theorem negative_action_bounds [NeZero d] {k : ℕ} (hsk : s ≤ k)
    (f : Hs (-s) d E) (φ : 𝓢(Domain d, ℂ)) :
    ‖action (-s) f φ‖ ≤ ‖f‖ * ‖ofSchwartz s φ‖ ∧
    ‖ofSchwartz s φ‖ ≤ ((d : ℝ) + 1) ^ ((k : ℝ) / 2) * testConstant d *
      ∑ α ∈ indices d k, ⨆ x : Domain d,
        (1 + ‖x‖) ^ d * ‖directional (coordinateDirections α) φ x‖ := by
  refine ⟨?_, test_seminorm_bound φ hsk⟩
  have he := action_norm_le f φ
  rw [neg_neg] at he
  exact he

/-- A direct verification of the negative-order dual pairing on two
arbitrary scalar Schwartz data. -/
theorem negative_duality_ofSchwartz (s : ℝ) (f φ : 𝓢(Domain d, ℂ)) :
    bilinearDuality s d (ofSchwartz (-s) f) (ofSchwartz s φ) = ∫ x, φ x * f x := by
  rw [bilinearDuality_action, action_ofSchwartz]
  rfl

end Curvature.Sobolev.Hs
