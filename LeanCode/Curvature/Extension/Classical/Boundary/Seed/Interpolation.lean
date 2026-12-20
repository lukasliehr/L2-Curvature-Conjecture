import Curvature.Extension.Classical.Free.Weight
import Curvature.Sobolev.PhysicalInterpolation

/-!
# Interpolation of the unweighted integer orders

The three Fourier representatives coincide after passage to the
common physical L² class. The lower-order and upper-order estimates
can therefore be interpolated even when one of the norms vanishes.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Boundary

open Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : X → E} {a b j m : ℕ}

open Weighted

theorem unweighted_mono {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : Region) (f : X → V) (hab : a ≤ b) :
    unweightedNorm Ω a f ≤ unweightedNorm Ω b f := by
  apply Ball.en_le_of_sq_le
  rw [unweightedNorm_sq, unweightedNorm_sq, unweightedSq, unweightedSq,
    Finset.sum_coe_sort (indices 3 a) (fun α => eLpNorm (derivative Ω α f) 2 (vol Ω) ^ 2),
    Finset.sum_coe_sort (indices 3 b) (fun α => eLpNorm (derivative Ω α f) 2 (vol Ω) ^ 2)]
  exact Finset.sum_le_sum_of_subset fun _ ha =>
    Weighted.mem_indices.mpr ((Weighted.mem_indices.mp ha).trans hab)

theorem δ_le_D (d : Data) (m : ℕ) : d.δ ≤ d.D m :=
  add_le_add (unweighted_mono _ _ (by omega)) (unweighted_mono _ _ (by omega))

theorem integer_interpolation (hf : ∀ i, MemSobolev ⊤ i f)
    (a : ℕ) (hm : 1 ≤ m) (hj : j ≤ m) :
    (unweightedNorm ⊤ (a+j) f).toReal ≤
      ((2:ℝ) ^ a * (unweightedNorm ⊤ a f).toReal) ^ (1 - (j:ℝ)/m) *
      ((2:ℝ) ^ (a+m) * (unweightedNorm ⊤ (a+m) f).toReal) ^ ((j:ℝ)/m) := by
  have h (i : ℕ) : ∃ u : Sobolev.Hs.realSpace (i:ℝ) 3 E,
      ⇑(Sobolev.Hs.realPhysical (Nat.cast_nonneg i) u) =ᵐ[volume] f ∧
      (unweightedNorm ⊤ i f).toReal ≤ ‖u‖ ∧
      ‖u‖ ≤ 2 ^ i * (unweightedNorm ⊤ i f).toReal := by
    obtain ⟨u, hu, hl, hh⟩ := (hf i).exists_realSpace
    refine ⟨u, hu, le_of_sq_le_sq hl (norm_nonneg _), le_of_sq_le_sq ?_ (by positivity)⟩
    rw [mul_pow, pow_right_comm, show (2:ℝ)^2 = 4 by norm_num]
    exact hh
  obtain ⟨u, hu, _, hub⟩ := h a
  obtain ⟨v, hv, _, hvb⟩ := h (a+m)
  obtain ⟨w, hw, hwb, _⟩ := h (a+j)
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  have h₀ : 0 ≤ (j:ℝ) / m := by positivity
  have h₁ : (j:ℝ) / m ≤ 1 := (div_le_one hm').mpr (by exact_mod_cast hj)
  have hb : blend a (a+m:ℕ) ((j:ℝ)/m) = (a+j:ℕ) := by
    unfold blend
    push_cast
    field_simp
    ring
  have hw' := interpolation_base (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast Nat.le_add_right a m) h₀ h₁ hb u v w hu hv hw
  exact hwb.trans (hw'.trans (mul_le_mul
    (Real.rpow_le_rpow (norm_nonneg _) hub (sub_nonneg.mpr h₁))
    (Real.rpow_le_rpow (norm_nonneg _) hvb h₀) (by positivity) (by positivity)))

end Curvature.Extension.Classical.Boundary
