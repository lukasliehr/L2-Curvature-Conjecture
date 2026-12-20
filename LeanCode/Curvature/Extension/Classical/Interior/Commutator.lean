import Curvature.Extension.Classical.Interior.Commutator.Core
import Curvature.Extension.Classical.Interior.Shift

/-!
# The shell commutator in L²

For `st:classical-extension:annulus-higher`, control every lower
operator norm by the sum of its Cartesian components and then use the
finite triangle inequality in L² on the larger shell. The resulting
constant is independent of the scale, the two stages and the field.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section

namespace Curvature.Extension.Classical.Interior

open Sobolev

variable {H : Shell} {u : X → SourceValue} {E : ℝ} {m : ℕ}

private theorem lower_mem (H : Shell) (m : ℕ) (hu : ContDiff ℝ ∞ u) :
    MemLp (fun x => ‖iteratedFDeriv ℝ m u x‖) 2 (volume.restrict H.larger.carrier) :=
  memLp_compact H.larger.compact
    (hu.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)).norm

private theorem lower_term (hu : ContDiff ℝ ∞ u)
    (hb : ∀ σ : Fin m → X, UnitDirections σ →
      lpNorm (jet σ u) 2 (volume.restrict H.larger.carrier) ≤ E) :
    lpNorm (fun x => ‖iteratedFDeriv ℝ m u x‖) 2 (volume.restrict H.larger.carrier) ≤
      (3:ℝ)^m * E := by
  let μ := volume.restrict H.larger.carrier
  let D (j : Fin m → Fin 3) := jet (axis ∘ j) u
  let w (j : Fin m → Fin 3) := fun x => ‖D j x‖
  have hd (j : Fin m → Fin 3) : MemLp (D j) 2 μ :=
    memLp_compact H.larger.compact (commutator_jet_smooth hu _).continuous
  have hw (j : Fin m → Fin 3) (_ : j ∈ Finset.univ) : MemLp (w j) 2 μ := (hd j).norm
  refine (lpNorm_mono_real (memLp_finsetSum' _ hw) ?_).trans
    ((lpNorm_sum_le hw (by norm_num)).trans ?_)
  · intro x
    rw [norm_norm, Finset.sum_apply]
    exact opNorm_le_sum_coords (iteratedFDeriv ℝ m u x)
  · calc
      _ ≤ ∑ _ : Fin m → Fin 3, E := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [show w j = fun x => ‖D j x‖ from rfl, lpNorm_norm (hd j).1]
        exact hb _ (fun i => (norm_axis _).le)
      _ = _ := by simp

private theorem lower_bound (hu : ContDiff ℝ ∞ u)
    (hb : ∀ n : ℕ, n < m → ∀ σ : Fin n → X, UnitDirections σ →
      lpNorm (jet σ u) 2 (volume.restrict H.larger.carrier) ≤ E) :
    lpNorm (lowerSize m u) 2 (volume.restrict H.larger.carrier) ≤
      (∑ i ∈ Finset.range m, (3:ℝ)^i) * E := by
  unfold lowerSize
  apply (lpNorm_sum_le (fun i _ => lower_mem H i hu) (by norm_num)).trans
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => lower_term hu (hb i (Finset.mem_range.mp hi))

private theorem supported_bound {f : X → SourceValue} {g : X → ℝ} {S : Set X} {A : ℝ}
    (hs : MeasurableSet S) (hm : MemLp g 2 (volume.restrict S)) (ha : 0 ≤ A)
    (hf : tsupport f ⊆ S) (hb : ∀ x ∈ S, ‖f x‖ ≤ A * g x) :
    lpNorm f 2 volume ≤ A * lpNorm g 2 (volume.restrict S) := by
  have hg := (memLp_indicator_iff_restrict hs).mpr hm
  refine (lpNorm_mono_real (hg.const_smul A) ?_).trans_eq ?_
  · intro x
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact hb x hx
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hf h)), indicator_of_notMem hx,
        norm_zero, mul_zero]
  · rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg ha,
      ← toReal_eLpNorm hg.1, eLpNorm_indicator_eq_eLpNorm_restrict hs, toReal_eLpNorm hm.1]

theorem commutator_bound (H : Shell) (χ : Radial.Transition) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R E t s : ℝ} {u : X → SourceValue},
      4 ≤ R → 0 ≤ E → 0 ≤ t → s ≤ 1 → t < s → ContDiff ℝ ∞ u →
      (∀ n : ℕ, n < m → ∀ σ : Fin n → X, UnitDirections σ →
        lpNorm (jet σ u) 2 (volume.restrict H.larger.carrier) ≤ E) →
      ∀ (a : Radial.Dir) (σ : Fin m → X), UnitDirections σ →
        lpNorm (commutator H t s χ R a σ u) 2 volume ≤ C * ((s-t)^m)⁻¹ * E := by
  obtain ⟨C,hC,h⟩ := commutator_pointwise H χ m
  refine ⟨C * (∑ i ∈ Finset.range m, (3:ℝ)^i), by positivity, ?_⟩
  intro R E t s u hR _ ht hs hts hu hb a σ hσ
  have hm : MemLp (lowerSize m u) 2 (volume.restrict H.larger.carrier) :=
    memLp_finsetSum' _ fun i _ => lower_mem H i hu
  have hg := sub_pos.mpr hts
  have ha : 0 ≤ C * ((s-t)^m)⁻¹ := by positivity
  have hh := (commutator_support H χ R a σ u ht hs hts).trans
    (H.stage_subset ⟨ht.trans hts.le, hs⟩)
  apply (supported_bound H.larger.compact.measurableSet hm ha hh (h hR ht hs hts hu a σ hσ)).trans
  refine (mul_le_mul_of_nonneg_left (lower_bound hu hb) ha).trans_eq ?_
  ring

end Curvature.Extension.Classical.Interior
