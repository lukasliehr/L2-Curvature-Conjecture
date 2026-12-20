import Curvature.Sobolev.Multinomial
import Curvature.Sobolev.Inclusion

/-!
# Integer orders and the sharp multi-index identity

The Fourier identity is pointwise on the multiplier before integration.
The finite sum is integrated only after proving each summand integrable.
We use the same family of weak derivatives throughout the comparison.
-/

noncomputable section

open MeasureTheory FourierTransform
open scoped Real

namespace Curvature.Sobolev

variable {d m : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Every weak partial through the indicated order has an `L²` representative. -/
def HasL2Partials [NormedSpace ℝ E] (m : ℕ) (f : L2Class d E) : Prop :=
  ∀ α ∈ indices d m, ∃ g : L2Class d E, HasWeakPartial ⊤ α f g

section Complex
variable [InnerProductSpace ℂ E] [CompleteSpace E]

def weightedTransform (m : ℕ) (f : L2Class d E) (ξ : Domain d) : E :=
  weight ξ ^ m • (𝓕 f : L2Class d E) ξ

theorem weakPartial_fourier (α : MultiIndex d) (f g : L2Class d E) :
    HasWeakPartial ⊤ α f g ↔
      (𝓕 g : L2Class d E) =ᵐ[volume] (fun ξ ↦ multiSymbol α ξ • (𝓕 f : L2Class d E) ξ) := by
  rw [HasWeakPartial, weakDeriv_iff_fourier]
  simp_rw [symbol_coordinates]

theorem exists_weakPartial_iff (α : MultiIndex d) (f : L2Class d E) :
    (∃ g : L2Class d E, HasWeakPartial ⊤ α f g) ↔
      MemLp (fun ξ ↦ multiSymbol α ξ • (𝓕 f : L2Class d E) ξ) 2 := by
  simp only [HasWeakPartial]
  rw [exists_weakDeriv_iff]
  simp_rw [symbol_coordinates]

theorem weightedTransform_sq (m : ℕ) (f : L2Class d E) (ξ : Domain d) :
    ‖weightedTransform m f ξ‖ ^ 2 = ∑ α ∈ indices d m,
      (coefficient m α : ℝ) * ‖multiSymbol α ξ • (𝓕 f : L2Class d E) ξ‖ ^ 2 := by
  rw [weightedTransform, norm_smul, Real.norm_of_nonneg (pow_nonneg (weight_pos ξ).le _),
    mul_pow, ← pow_mul', weight_multinomial, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [norm_smul, mul_pow, mul_assoc]

theorem integrable_weighted_terms {f : L2Class d E} (h : HasL2Partials m f) :
    ∀ α ∈ indices d m, Integrable (fun ξ ↦ (coefficient m α : ℝ) *
      ‖multiSymbol α ξ • (𝓕 f : L2Class d E) ξ‖ ^ 2) := by
  intro α hα
  have hm := (exists_weakPartial_iff α f).mp (h α hα)
  exact ((memLp_two_iff_integrable_sq_norm hm.1).mp hm).const_mul _

/-- `sc:fourier:plancherel` (c), without a prior assumption that the
frequency weight produces an integrable function. -/
theorem hasL2Partials_iff (m : ℕ) (f : L2Class d E) :
    HasL2Partials m f ↔ MemLp (weightedTransform m f) 2 := by
  constructor
  · intro h
    have hc : Continuous (fun ξ : Domain d ↦ weight ξ ^ m) := continuous_weight.pow _
    have ha : AEStronglyMeasurable (weightedTransform m f) volume :=
      hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
    apply (memLp_two_iff_integrable_sq_norm ha).mpr
    simp_rw [weightedTransform_sq]
    exact integrable_finsetSum _ (integrable_weighted_terms h)
  · intro h α hα
    apply (exists_weakPartial_iff _ _).mpr
    have hc : Continuous (multiSymbol α) := by
      rw [show multiSymbol α = symbol (coordinateDirections α) from
        funext fun ξ ↦ (symbol_coordinates α ξ).symm]
      exact continuous_symbol _
    refine h.mono (hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)) ?_
    filter_upwards with ξ
    rw [norm_smul, weightedTransform, norm_smul,
      Real.norm_of_nonneg (pow_nonneg (weight_pos ξ).le _)]
    exact mul_le_mul_of_nonneg_right (norm_multiSymbol_le hα ξ) (norm_nonneg _)

omit [CompleteSpace E] in
theorem l2_norm_sq (f : L2Class d E) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    (@norm_sq_eq_re_inner ℂ _ _ _ _ (f x)).symm)

theorem weakPartial_norm_sq {α : MultiIndex d} {f g : L2Class d E}
    (h : HasWeakPartial ⊤ α f g) :
    ‖g‖ ^ 2 = ∫ ξ, ‖multiSymbol α ξ • (𝓕 f : L2Class d E) ξ‖ ^ 2 := by
  rw [← Lp.norm_fourier_eq g, l2_norm_sq]
  apply integral_congr_ae
  filter_upwards [(weakPartial_fourier α f g).mp h] with ξ hξ using by rw [hξ]

/-- The factorial-weighted identity for an arbitrary chosen family. -/
theorem weighted_norm_sq {f : L2Class d E} {g : MultiIndex d → L2Class d E}
    (hg : ∀ α ∈ indices d m, HasWeakPartial ⊤ α f (g α))
    (hf : MemLp (weightedTransform m f) 2) :
    ‖hf.toLp _‖ ^ 2 = ∑ α ∈ indices d m, (coefficient m α : ℝ) * ‖g α‖ ^ 2 := by
  have hp : HasL2Partials m f := fun α hα ↦ ⟨_, hg α hα⟩
  rw [l2_norm_sq]
  calc
    _ = ∫ ξ, ‖weightedTransform m f ξ‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with ξ hξ using by rw [hξ]
    _ = _ := by
      simp_rw [weightedTransform_sq]
      rw [integral_finsetSum _ (integrable_weighted_terms hp)]
      exact Finset.sum_congr rfl fun α hα ↦ by
        rw [integral_const_mul, weakPartial_norm_sq (hg α hα)]

theorem sum_norm_bounds {G : Type*} [NormedAddCommGroup G]
    (m : ℕ) (g : MultiIndex d → G) :
    (∑ α ∈ indices d m, ‖g α‖ ^ 2) ≤
      ∑ α ∈ indices d m, (coefficient m α : ℝ) * ‖g α‖ ^ 2 ∧
    (∑ α ∈ indices d m, (coefficient m α : ℝ) * ‖g α‖ ^ 2) ≤
      ((d : ℝ) + 1) ^ m * ∑ α ∈ indices d m, ‖g α‖ ^ 2 := by
  constructor
  · refine Finset.sum_le_sum fun α _ ↦ le_mul_of_one_le_left (sq_nonneg _) ?_
    exact_mod_cast coefficient_pos m α
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ ha ↦ mul_le_mul_of_nonneg_right
      (coefficient_le ha) (sq_nonneg _)

/-- The two inequalities in `sc:fourier:plancherel` (c), with no loss
at order zero. -/
theorem weighted_norm_bounds {f : L2Class d E} {g : MultiIndex d → L2Class d E}
    (hg : ∀ α ∈ indices d m, HasWeakPartial ⊤ α f (g α))
    (hf : MemLp (weightedTransform m f) 2) :
    (∑ α ∈ indices d m, ‖g α‖ ^ 2) ≤ ‖hf.toLp _‖ ^ 2 ∧
    ‖hf.toLp _‖ ^ 2 ≤ ((d : ℝ) + 1) ^ m * ∑ α ∈ indices d m, ‖g α‖ ^ 2 := by
  rw [weighted_norm_sq hg hf]
  exact sum_norm_bounds _ _

namespace Hs

/-- `sc:fourier:hilbert-spaces` (e). The order-m space is identified
with its physical range. -/
theorem mem_integer_iff (m : ℕ) (f : L2Class d E) :
    f ∈ Set.range (physical (d := d) (E := E) (Nat.cast_nonneg m)) ↔ HasL2Partials m f := by
  rw [mem_range_physical_iff, hasL2Partials_iff]
  simp only [Real.rpow_natCast]
  rfl

theorem physical_weighted (m : ℕ) (u : Hs (m : ℝ) d E) :
    weightedTransform m (physical (Nat.cast_nonneg m) u) =ᵐ[volume] u.stored := by
  filter_upwards [fourier_physical (Nat.cast_nonneg m) u] with ξ hξ
  rw [weightedTransform, hξ, ← Real.rpow_natCast, recover]

theorem integer_norm_sq {u : Hs (m : ℝ) d E} {g : MultiIndex d → L2Class d E}
    (hg : ∀ α ∈ indices d m,
      HasWeakPartial ⊤ α (physical (Nat.cast_nonneg m) u) (g α)) :
    ‖u‖ ^ 2 = ∑ α ∈ indices d m, (coefficient m α : ℝ) * ‖g α‖ ^ 2 := by
  have h := physical_weighted m u
  have hm := (Lp.memLp u.stored).ae_eq h.symm
  have he : hm.toLp _ = u.stored := Lp.ext (hm.coeFn_toLp.trans h)
  rw [← weighted_norm_sq hg hm, he]
  rfl

theorem integer_norm_bounds {u : Hs (m : ℝ) d E} {g : MultiIndex d → L2Class d E}
    (hg : ∀ α ∈ indices d m,
      HasWeakPartial ⊤ α (physical (Nat.cast_nonneg m) u) (g α)) :
    (∑ α ∈ indices d m, ‖g α‖ ^ 2) ≤ ‖u‖ ^ 2 ∧
      ‖u‖ ^ 2 ≤ ((d : ℝ) + 1) ^ m * ∑ α ∈ indices d m, ‖g α‖ ^ 2 := by
  rw [integer_norm_sq hg]
  exact sum_norm_bounds _ _

end Hs
end Complex

end Curvature.Sobolev
