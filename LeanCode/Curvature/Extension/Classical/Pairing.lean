import Curvature.Extension.Classical.Norms
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Completed volume and the ordered inner product

Definition 42.1, `st:classical-extension:notation`. Every weighted
component is computed using the completion of the already restricted
measure. The ordered pairing counts one term per coordinate word,
with no symmetrization of repeated slots.
-/

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

abbrev completed (U : Region) := NullMeasurableSpace X (vol U)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Region} {s : ℕ} {ν : ℝ} {f : X → E}

theorem multiSq_completion (hf : LocalSobolev U s f) (ν : ℝ) :
    multiSq U s ν f = ∑ α : JetIndex s,
      eLpNorm (α := completed U) (term U ν α.val f) 2 (vol U).completion ^ 2 := by
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [size_completion (term_measurable hf ν α)]
  rfl

theorem unweightedSq_completion (hf : LocalSobolev U s f) :
    unweightedSq U s f = ∑ α : JetIndex s,
      eLpNorm (α := completed U) (derivative U α.val f) 2 (vol U).completion ^ 2 := by
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [size_completion (hf.derivative_local α).aestronglyMeasurable]

theorem orderedSq_completion (hf : LocalSobolev U s f) (ν : ℝ) :
    orderedSq U s ν f = ∑ σ : Word s,
      eLpNorm (α := completed U) (term U ν (toIndex σ).val f) 2 (vol U).completion ^ 2 := by
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [size_completion (term_measurable hf ν (toIndex σ))]
  rfl

section Pairing

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {u v : X → F}

/-- Integrate all ordered slots using the Hilbert structure of the target. -/
def orderedPairing (U : Region) (s : ℕ) (ν : ℝ) (u v : X → F) : ℝ :=
  ∑ σ : Word s, ∫ x, ⟪term U ν (toIndex σ).val u x,
    term U ν (toIndex σ).val v x⟫ ∂(vol U).completion

omit [CompleteSpace F] in
theorem orderedPairing_eq (U : Region) (s : ℕ) (ν : ℝ) (u v : X → F) :
    orderedPairing U s ν u v =
      ∑ σ : Word s, ∫ x, ⟪term U ν (toIndex σ).val u x,
        term U ν (toIndex σ).val v x⟫ ∂vol U :=
  Finset.sum_congr rfl fun _ _ => integral_completion_eq

theorem orderedPairing_integrable (hu : Mem U s ν u) (hv : Mem U s ν v) (σ : Word s) :
    Integrable (α := completed U) (fun x => ⟪term U ν (toIndex σ).val u x,
      term U ν (toIndex σ).val v x⟫) (vol U).completion :=
  (integrable_completion_iff (μ := vol U)
    (f := fun x => ⟪term U ν (toIndex σ).val u x, term U ν (toIndex σ).val v x⟫)).mpr (by
      have h₁ := hu.term_mem (toIndex σ)
      have h₂ := hv.term_mem (toIndex σ)
      refine (h₁.norm.integrable_mul h₂.norm).mono' (h₁.1.inner h₂.1) ?_
      exact .of_forall fun _ => norm_inner_le_norm _ _)

theorem orderedPairing_self (hu : Mem U s ν u) :
    orderedPairing U s ν u u = (orderedNorm U s ν u).toReal ^ 2 := by
  rw [orderedPairing_eq, ← ENNReal.toReal_pow, orderedNorm_sq, orderedSq, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    have hm := hu.term_mem (toIndex σ)
    simp only [real_inner_self_eq_norm_sq, termNorm, eLpNorm_two_sq]
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _)
      ((memLp_two_iff_integrable_sq_norm hm.1).mp hm).1]
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · exact fun σ _ => ENNReal.pow_ne_top (hu.term_mem (toIndex σ)).eLpNorm_ne_top

end Pairing
end Curvature.Extension.Classical
