import Curvature.Aggregation.CompactEndpoints.EndHalves
import Curvature.Aggregation.CompactEstimates.CurrentRows

/-!
# The endpoint bound of the compact estimates

The second estimate of Lemma `st:fd140-2:compact-estimates`. The half of the amplitude has the
slots `∇f` and `Θf` of the inverse degree two and `αf` of the inverse degree three. The caps on the
slices cost `√Λ`, `η√Λ` and `η√Λ`. Since `Λ⁻²θ⁻²√Λ = Λ^(-1/2) r⁻²` and `Λ⁻²θ⁻³√Λ = r⁻³`, the bound
`|𝔖B_t(f,f')| ≤ C E (r⁻³ + Λ^(-1/2) r⁻²)` follows for `t = 0, S`, with `C` fixed before the datum.
-/

open MeasureTheory Set
open scoped ENNReal Real
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open CompactEndpoints (faceHalf sliceFace)
open CompactEstimates (RowPairing rateConstant rate_row slopeConstant slope_row)
open CompactNormal (slice_measure symbol_cylinder)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {κ : ProductConstants}

namespace PairDatum

variable (d : PairDatum C κ) {t : ℝ}

/-- The two powers of the frequency at the size `√Λ`. -/
theorem end_costs : d.Λ ^ (-2:ℤ) * d.gap ^ (-2:ℤ) * √d.Λ = d.Λ ^ (-1/2 : ℝ) * d.r ^ (-2:ℤ) ∧
    d.Λ ^ (-2:ℤ) * d.gap ^ (-3:ℤ) * √d.Λ = d.r ^ (-3:ℤ) := by
  have h (n : ℤ) := d.record.toScalarPair.degree_cost n (1/2)
  have h₂ := h 2
  have h₃ := h 3
  rw [← Real.sqrt_eq_rpow] at h₂ h₃
  rw [show (1/2 - 2 + ((2:ℤ) : ℝ) / 2 : ℝ) = -1/2 by norm_num] at h₂
  rw [show (1/2 - 2 + ((3:ℤ) : ℝ) / 2 : ℝ) = 0 by norm_num,Real.rpow_zero,one_mul] at h₃
  exact ⟨h₂,h₃⟩

/-- The constant of the endpoints, fixed after the numerical bounds of the pair. -/
def endConstant (κ : ProductConstants) : ℝ :=
  |slopeConstant κ.toNormalConstants.toGeometryConstants| * (2 * π * κ.Kb * κ.Kb) +
    |rateConstant κ.toNormalConstants.toGeometryConstants| * (2 * π * κ.Kf ^ 2 * κ.Kb)

theorem endConstant_nonneg (κ : ProductConstants) : 0 ≤ endConstant κ := by
  have h := zero_le_one.trans κ.toNormalConstants.one_le_Kb
  unfold endConstant
  positivity

/-- The pairing of the first half of the amplitude on the two end slices. -/
theorem end_half (ht : t ∈ ({0,d.S} : Set ℝ)) :
    RowPairing d.record.toGeometryPair (sliceFace d.X.charted t) (faceHalf d.phase d.f)
      (endConstant κ * d.E * (d.r ^ (-3:ℤ) + d.Λ ^ (-1/2 : ℝ) * d.r ^ (-2:ℤ))) := by
  have ht' := CompactNormal.end_time d.X.charted ht
  have hμ := slice_measure d.record.toGeometryPair ht'
  have hf := symbol_cylinder d.record.toGeometryPair
  have hb := zero_le_one.trans κ.toNormalConstants.one_le_Kb
  have hη₀ := d.spec.1.2.2.1.le
  have hη₁ : d.η ≤ 1 := d.spec.1.2.2.2.trans (by norm_num)
  have hE := d.sizes.2.2.2.2
  have eE := d.record_eq.2.2.2.2.2.2.1
  have hΛ := d.sizes.1.le
  have hr := d.sizes.2.1.le
  have H := d.end_products ht
  have h₁ := slope_row d.record.toGeometryPair hμ d.record.frame hf
    (L := 2 * π * κ.Kb * √d.Λ * κ.Kb) (by positivity) hf fun k l => (H k l).1
  have h₂ := rate_row d.record.toGeometryPair hμ d.record.frame hf
    (L := 2 * π * (κ.Kf ^ 2 * d.η) * √d.Λ * κ.Kb) (by positivity) hf
      (fun k l => (H k l).2.1) fun k l => (H k l).2.2
  refine (h₁.add hμ h₂).mono ?_
  obtain ⟨c₂,c₃⟩ := d.end_costs
  let a : ℝ := slopeConstant κ.toNormalConstants.toGeometryConstants
  let K : ℝ := rateConstant κ.toNormalConstants.toGeometryConstants
  have k₂ : 0 ≤ d.Λ ^ (-1/2 : ℝ) * d.r ^ (-2:ℤ) :=
    mul_nonneg (Real.rpow_nonneg hΛ _) (zpow_nonneg hr _)
  have k₃ : 0 ≤ d.r ^ (-3:ℤ) := zpow_nonneg hr _
  have m₁ : a * (d.Λ ^ (-2:ℤ) * d.gap ^ (-2:ℤ) * (d.E * (2 * π * κ.Kb * √d.Λ * κ.Kb))) ≤
      |a| * (2 * π * κ.Kb * κ.Kb) * d.E * (d.r ^ (-3:ℤ) + d.Λ ^ (-1/2 : ℝ) * d.r ^ (-2:ℤ)) := by
    calc _ = a * (2 * π * κ.Kb * κ.Kb * d.E * (d.Λ ^ (-2:ℤ) * d.gap ^ (-2:ℤ) * √d.Λ)) := by ring
      _ ≤ |a| * (2 * π * κ.Kb * κ.Kb * d.E * (d.Λ ^ (-1/2 : ℝ) * d.r ^ (-2:ℤ))) := by
          rw [c₂]
          exact mul_le_mul_of_nonneg_right (le_abs_self a) (by positivity)
      _ ≤ |a| * (2 * π * κ.Kb * κ.Kb * d.E *
            (d.r ^ (-3:ℤ) + d.Λ ^ (-1/2 : ℝ) * d.r ^ (-2:ℤ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (abs_nonneg a)
          exact le_add_of_nonneg_left k₃
      _ = _ := by ring
  have m₂ : K * (d.Λ ^ (-2:ℤ) * d.gap ^ (-3:ℤ) *
        (d.E * (2 * π * (κ.Kf ^ 2 * d.η) * √d.Λ * κ.Kb))) ≤
      |K| * (2 * π * κ.Kf ^ 2 * κ.Kb) * d.E *
        (d.r ^ (-3:ℤ) + d.Λ ^ (-1/2 : ℝ) * d.r ^ (-2:ℤ)) := by
    calc _ = K * (2 * π * κ.Kf ^ 2 * κ.Kb * d.E * d.η *
          (d.Λ ^ (-2:ℤ) * d.gap ^ (-3:ℤ) * √d.Λ)) := by ring
      _ ≤ |K| * (2 * π * κ.Kf ^ 2 * κ.Kb * d.E * d.η * d.r ^ (-3:ℤ)) := by
          rw [c₃]
          exact mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
      _ ≤ |K| * (2 * π * κ.Kf ^ 2 * κ.Kb * d.E * 1 *
            (d.r ^ (-3:ℤ) + d.Λ ^ (-1/2 : ℝ) * d.r ^ (-2:ℤ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hη₁
            (by positivity)) (le_add_of_nonneg_right k₂) k₃ (by positivity)) (abs_nonneg K)
      _ = _ := by ring
  rw [eE]
  refine (add_le_add m₁ m₂).trans_eq ?_
  rw [endConstant]
  ring

/-- The two orders of the endpoint rows. -/
theorem end_bound (ht : t ∈ ({0,d.S} : Set ℝ)) : |d.sym fun d => d.Bt d.f d.f t| ≤
    2 * endConstant κ * d.E * (d.r ^ (-3:ℤ) + d.Λ ^ (-1/2 : ℝ) * d.r ^ (-2:ℤ)) := by
  obtain ⟨-,⟨eΛ,-,er,-,eE⟩,-⟩ := d.swap_eq
  have h := (d.swap.end_half ht).2
  rw [eΛ,er,eE] at h
  exact (d.end_orders (CompactNormal.end_time d.X.charted ht) (d.end_half ht) h).trans_eq (by ring)

end PairDatum

/-- **Lemma** `st:fd140-2:compact-estimates`, the endpoints. The constant is fixed after the choices
of the prefix and the numerical bounds, before the datum. For `t = 0` and `t = S`,
`|𝔖B_t(f,f')| ≤ K E (r⁻³ + Λ^(-1/2) r⁻²)`. -/
theorem compact_endpoints (C : PrefixChoices p) (κ : ProductConstants) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ d : PairDatum C κ, ∀ t ∈ ({0,d.S} : Set ℝ), |d.sym fun d => d.Bt d.f d.f t| ≤
      K * d.E * (d.r ^ (-3:ℤ) + d.Λ ^ (-1/2 : ℝ) * d.r ^ (-2:ℤ)) :=
  ⟨2 * PairDatum.endConstant κ,mul_nonneg zero_le_two (PairDatum.endConstant_nonneg κ),
    fun d _ ht => d.end_bound ht⟩

end Curvature.Aggregation
