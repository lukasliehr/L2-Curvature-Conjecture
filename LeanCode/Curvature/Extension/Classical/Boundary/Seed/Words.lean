import Curvature.Extension.Classical.Boundary.Seed.Path
import Curvature.Extension.Classical.Boundary.Seed.Interpolation
import Curvature.Extension.Radial.RayTests

/-!
# Extra derivatives before the low norm

The injection adding a fixed multi-index loses no constant in the
unweighted square sum. All low-order weights on the compact support
are then bounded independently of the extra derivative order.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Boundary

open Weighted Sobolev

private theorem append_coordinates (α β : Weighted.Index) :
    (coordinateDirections α ++ coordinateDirections β).Perm (coordinateDirections (α+β)) := by
  have he : (Mixed.word α ++ Mixed.word β).Perm (Mixed.word (α+β)) := by
    apply List.perm_iff_count.mpr
    intro i
    rw [List.count_append]
    change Sobolev.multiplicity _ i + Sobolev.multiplicity _ i = Sobolev.multiplicity _ i
    rw [Mixed.multiplicity_word, Mixed.multiplicity_word, Mixed.multiplicity_word]
    rfl
  simpa only [List.map_append, Mixed.word, List.map_flatMap, List.map_replicate,
    axis, coordinateDirections] using he.map axis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : X → E} {s j : ℕ} {ν : ℝ} {β : Weighted.Index}

def extraIndex (s : ℕ) {j : ℕ} (β : Weighted.Index) (hβ : degree β = j) :
    JetIndex s ↪ JetIndex (s+j) where
  toFun α := ⟨β + α.val, Weighted.mem_indices.mpr (by
    have h := Weighted.mem_indices.mp α.property
    rw [show degree (β + α.val) = degree β + degree α.val from
      by simp [degree, Finset.sum_add_distrib], hβ]
    omega)⟩
  inj' _ _ he := Subtype.ext (add_left_cancel (congrArg Subtype.val he))

theorem unweighted_partial (hf : ContDiff ℝ (∞ : ℕ∞ω) f) (s : ℕ)
    (hβ : degree β = j) :
    unweightedNorm ⊤ s (directional (coordinateDirections β) f) ≤ unweightedNorm ⊤ (s+j) f := by
  let g := directional (coordinateDirections β) f
  let e := extraIndex s β hβ
  have hg := directional_contDiff hf (coordinateDirections β)
  have he (α : JetIndex s) : derivative ⊤ α.val g =ᵐ[vol ⊤] derivative ⊤ (e α).val f := by
    have h₁ := hasWeakPartial_of_contDiffOn (Ω := ⊤) hf.contDiffOn β
    have h₂ := derivative_spec (hasWeakPartial_of_contDiffOn (Ω := ⊤) hg.contDiffOn α.val)
    exact (derivative_unique ((HasWeakDeriv.append h₁ h₂).perm
      (append_coordinates β α.val))).symm
  apply Ball.en_le_of_sq_le
  rw [unweightedNorm_sq, unweightedNorm_sq, unweightedSq, unweightedSq]
  let w (a : JetIndex (s+j)) := eLpNorm (derivative ⊤ a.val f) 2 (vol ⊤) ^ 2
  calc
    _ = ∑ α, w (e α) := Finset.sum_congr rfl fun α _ => congrArg (· ^ 2)
      (eLpNorm_congr_ae (he α))
    _ = ∑ a ∈ Finset.univ.map e, w a := (Finset.sum_map _ _ _).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

def lowFactor (s : ℕ) (ν : ℝ) : ℝ := Real.sqrt s.factorial * weightBound s ν

theorem lowFactor_nonneg (s : ℕ) (ν : ℝ) : 0 ≤ lowFactor s ν :=
  mul_nonneg (Real.sqrt_nonneg _) (weightBound_pos _ _).le

theorem shifted_ordered_bound (hf : ContDiff ℝ (∞ : ℕ∞ω) f)
    (hk : HasCompactSupport f) (hs : tsupport f ⊆ (B (5/4) : Set X))
    (σ : Fin j → Spatial) {u : Ordered E s ν}
    (hu : u.repr =ᵐ[volume] Interior.jet (axis ∘ σ) f) :
    ‖u‖ ≤ lowFactor s ν * (unweightedNorm ⊤ (s+j) f).toReal := by
  let β := Weighted.multiplicity σ
  let g := directional (coordinateDirections β) f
  have hg := directional_contDiff hf (coordinateDirections β)
  have he : u.repr =ᵐ[vol ⊤] g :=
    ae_restrict_of_ae (hu.trans (.of_forall fun _ => Ball.string_eq_coordinate σ hf.contDiffAt))
  have hh : tsupport g ⊆ (B (5/4) : Set X) :=
    (Radial.directional_support _).trans hs
  have h₁ := (ordered_comparison ⊤ s ν g).2
  have h₂ := (multiNorm_of_support hg hh s ν).trans
    (mul_le_mul_right (unweighted_partial hf s (degree_multiplicity σ)) _)
  have hb : ENNReal.ofReal ‖u‖ ≤ ENNReal.ofReal (lowFactor s ν) * unweightedNorm ⊤ (s+j) f := by
    rw [Ordered.norm_eq, (norms_congr u.mem.1 he ν).2.2, lowFactor,
      ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_assoc]
    exact h₁.trans (mul_le_mul_right h₂ _)
  have ht := (Ball.compact_memSobolev hf hk ⊤ (s+j)).2.ne
  have ht' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht) hb
  rwa [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (lowFactor_nonneg _ _)] at ht'

end Curvature.Extension.Classical.Boundary
