import Curvature.Aggregation.CompactEndpoints.EndBound
import Curvature.Aggregation.CompactEstimates.BulkHalf
import Curvature.Aggregation.CompactNormal.FirstAdjoint

/-!
# The compact estimates and the first adjoint

Lemma `st:fd140-2:compact-estimates` and Proposition `st:p1-first:full`. By the paired identity
`𝔖A_tr = -Re I[Div₄(𝒮W/h)/(λλ')]` the bulk row is the sum of two ordered halves. The first half is
bounded by the seven products of caps for the pair, the second one by the same products for the pair
in the opposite order, with one constant. The endpoints are `compact_endpoints`. The first adjoint
follows from these estimates, the ordered identity and the bounds of the directed rows.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open CapInputs
open CompactEstimates
open CompactNormal (symbol_cylinder volume_measure)
open CompactSpatial (transportDivergence)
open PreparedPair (nullSlope)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {κ : ProductConstants}

namespace PairDatum

/-- The constant of one ordered half of the bulk row. -/
def bulkConstant (C : PrefixChoices p) (κ : ProductConstants) (Ct : ℝ) : ℝ :=
  (2 * slopeConstant κ.toNormalConstants.toGeometryConstants +
    lapseConstant κ.toNormalConstants.toGeometryConstants +
      2 * rateConstant κ.toNormalConstants.toGeometryConstants) * capConstant C κ Ct

theorem bulkConstant_nonneg (C : PrefixChoices p) (κ : ProductConstants) {Ct : ℝ} (hC : 0 ≤ Ct) :
    0 ≤ bulkConstant C κ Ct := by
  obtain ⟨h₁,h₂,h₃⟩ := row_constants κ.toNormalConstants.toGeometryConstants
  exact mul_nonneg (by linarith) (capConstant_parts C κ hC).2.2.1

variable (d : PairDatum C κ) {Ct : ℝ}

/-- One ordered half of the bulk row. -/
theorem bulk_half (hC : 0 ≤ Ct) (h : d.SourceBounds Ct) :
    RowPairing d.record.toGeometryPair d.X.charted.dV
      (currentHalf d.phase d.f (nullSlope d.phase d.f))
        (bulkConstant C κ Ct * d.E * (d.r ^ (-3:ℤ) + d.Λ ^ (-1/12 : ℝ) * d.r ^ (-2:ℤ))) := by
  obtain ⟨-,-,a₀,-⟩ := capConstant_parts C κ hC
  obtain ⟨b₀,b₁,-⟩ := d.size_powers
  obtain ⟨h₁,h₂⟩ := d.slope_products hC h
  obtain ⟨h₄,h₅⟩ := d.source_products hC h
  obtain ⟨c₂,c₃⟩ := d.size_costs
  obtain ⟨k₁,k₂,k₃⟩ := row_constants κ.toNormalConstants.toGeometryConstants
  have hT := d.turn_bound hC
  have eE : d.record.toGeometryPair.E = d.E := d.record_eq.2.2.2.2.2.2.1
  refine (half_row d.record.toGeometryPair (volume_measure d.record.toGeometryPair) d.record.frame
    (symbol_cylinder d.record.toGeometryPair) d.source_cylinder (mul_nonneg a₀ b₀)
      (mul_nonneg a₀ b₁) h₁ h₂ (d.lapse_products hC h) h₄ h₅
        ((h.shear d.record.frame).mono hT) ((h.turn d.record.frame).mono hT)).mono ?_
  rw [eE]
  let s : ℝ := slopeConstant κ.toNormalConstants.toGeometryConstants
  let l : ℝ := lapseConstant κ.toNormalConstants.toGeometryConstants
  let ρ : ℝ := rateConstant κ.toNormalConstants.toGeometryConstants
  have hsl : 0 ≤ 2 * s + l := add_nonneg (mul_nonneg zero_le_two k₁) k₃
  have hr : 0 ≤ d.r ^ (-3:ℤ) := zpow_nonneg d.sizes.2.1.le _
  have hE := d.sizes.2.2.2.2
  calc _ = (2 * s + l) * (capConstant C κ Ct * d.E *
          (d.record.spectral.Λ ^ (-2:ℤ) * d.record.gap ^ (-2:ℤ) * d.slopeSize)) +
        2 * ρ * (capConstant C κ Ct * d.E *
          (d.record.spectral.Λ ^ (-2:ℤ) * d.record.gap ^ (-3:ℤ) * d.turnSize)) := by ring
    _ = (2 * s + l) * (capConstant C κ Ct * d.E * (d.Λ ^ (-1/12 : ℝ) * d.r ^ (-2:ℤ))) +
        2 * ρ * (capConstant C κ Ct * d.E *
          (d.r ^ (-3:ℤ) + d.Λ ^ (-1/12 : ℝ) * d.r ^ (-2:ℤ))) := by rw [c₂,c₃]
    _ ≤ (2 * s + l) * (capConstant C κ Ct * d.E *
          (d.r ^ (-3:ℤ) + d.Λ ^ (-1/12 : ℝ) * d.r ^ (-2:ℤ))) +
        2 * ρ * (capConstant C κ Ct * d.E *
          (d.r ^ (-3:ℤ) + d.Λ ^ (-1/12 : ℝ) * d.r ^ (-2:ℤ))) :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left hr) (mul_nonneg a₀ hE)) hsl) le_rfl
    _ = _ := by
        rw [bulkConstant]
        ring

/-- The two orders of the bulk row. -/
theorem bulk_bound (hC : 0 ≤ Ct) (h : d.SourceBounds Ct) (h' : d.swap.SourceBounds Ct) :
    |d.sym fun d => d.Atr| ≤ 2 * bulkConstant C κ Ct * d.E *
      (d.r ^ (-3:ℤ) + d.Λ ^ (-1/12 : ℝ) * d.r ^ (-2:ℤ)) := by
  have hμ := volume_measure d.record.toGeometryPair
  obtain ⟨-,⟨eΛ,-,er,-,eE⟩,-,hs,-⟩ := d.swap_eq
  have hs' : d.swap.record.toGeometryPair = d.record.toGeometryPair.swap := by
    rw [hs]
    rfl
  have r₁ := d.bulk_half hC h
  have r₂ : RowPairing d.record.toGeometryPair.swap d.X.charted.dV
      (currentHalf d.phase d.f (nullSlope d.phase d.f))
        (bulkConstant C κ Ct * d.E * (d.r ^ (-3:ℤ) + d.Λ ^ (-1/12 : ℝ) * d.r ^ (-2:ℤ))) := by
    have h₀ := d.swap.bulk_half hC h'
    rw [eΛ,er,eE,hs'] at h₀
    exact h₀
  have h₁ := (r₁.add hμ (RowPairing.swap hμ r₂)).congr hμ
    (B' := transportDivergence d.phase d.f d.f) fun q hq θ hθ θ' hθ' =>
      transportDivergence_half d.phase d.f d.row_scalars.1
        ⟨⟨hq,mem_univ _⟩,(d.record.across_caps hq hθ hθ').2.2.2.1⟩
  rw [d.spatial_current.2.2.1,abs_neg]
  exact (Complex.abs_re_le_norm _).trans (h₁.2.trans_eq (by ring))

end PairDatum

/-- **Lemma** `st:fd140-2:compact-estimates`. The constant is fixed after the choices of the prefix
and the numerical bounds of the pair, before the datum. For every prepared pair
`|𝔖A_tr| ≤ K E (r⁻³+Λ^(-1/12) r⁻²)` and `|𝔖B_t(f,f')| ≤ K E (r⁻³+Λ^(-1/2) r⁻²)` for `t = 0, S`. -/
theorem compact_estimates (C : PrefixChoices p) (κ : ProductConstants) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ d : PairDatum C κ,
      |d.sym fun d => d.Atr| ≤ K * d.E * (d.r ^ (-3:ℤ) + d.Λ ^ (-1/12 : ℝ) * d.r ^ (-2:ℤ)) ∧
      ∀ t ∈ ({0,d.S} : Set ℝ), |d.sym fun d => d.Bt d.f d.f t| ≤
        K * d.E * (d.r ^ (-3:ℤ) + d.Λ ^ (-1/2 : ℝ) * d.r ^ (-2:ℤ)) := by
  obtain ⟨Ct,hC,H⟩ := PairDatum.exists_source C κ
  obtain ⟨K₂,hK₂,h₂⟩ := compact_endpoints C κ
  have hK₁ : 0 ≤ 2 * PairDatum.bulkConstant C κ Ct :=
    mul_nonneg zero_le_two (PairDatum.bulkConstant_nonneg C κ hC)
  refine ⟨2 * PairDatum.bulkConstant C κ Ct + K₂,add_nonneg hK₁ hK₂,fun d => ?_⟩
  have h₀ (a : ℝ) : 0 ≤ d.r ^ (-3:ℤ) + d.Λ ^ a * d.r ^ (-2:ℤ) :=
    add_nonneg (zpow_nonneg d.sizes.2.1.le _) (mul_nonneg (Real.rpow_nonneg d.sizes.1.le _)
      (zpow_nonneg d.sizes.2.1.le _))
  have hE := d.sizes.2.2.2.2
  exact ⟨(d.bulk_bound hC (H d) (H d.swap)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK₂) hE) (h₀ _)),
    fun t ht => (h₂ d t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK₁) hE) (h₀ _))⟩

/-- **Proposition** `st:p1-first:full`. There is `K ≥ 1`, fixed after the choices of the prefix and
the numerical bounds of the pair and before the datum, such that for every prepared pair the cap
fields `V_ν, V_ν'` belong to `L²(dV;ℂ)` and
`|2 Re ⟨V_ν,V_ν'⟩ - 𝔖I[c₊f U(f')]| ≤ K E 𝓡_j(r)`. The displayed pairings exist absolutely and the
complex pairing is linear in its first slot. -/
theorem first_adjoint (C : PrefixChoices p) (κ : ProductConstants) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ d : PairDatum C κ, FirstAdjoint K d := by
  obtain ⟨K₁,hK₁,h⟩ := compact_estimates C κ
  exact first_adjoint_of C κ hK₁ h

end Curvature.Aggregation
