import Curvature.Weighted.Ordered
import Curvature.Sobolev.SchwartzCoordinates

/-!
# Comparing Cartesian and Fréchet derivatives

The uniform coordinate estimates used by Theorem 24.7,
`sc:extension:all-orders`, part05.tex lines 5779–5852. Only the three
spatial directions contribute to the comparison constant. The target
may be any real normed space, and the empty tuple is included.
-/

open Filter Set
open scoped ContDiff Topology

namespace Curvature.Extension.Ball

open Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Weighted.X → E} {y : Weighted.X}

private theorem finite_neighbourhood (i : ℕ) (hf : ContDiffAt ℝ ∞ f y) :
    ∃ U, IsOpen U ∧ y ∈ U ∧ ContDiffOn ℝ i f U := by
  obtain ⟨S, hS, h⟩ := hf.contDiffOn (m := i)
    (by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤)) (by simp)
  exact ⟨interior S, isOpen_interior, mem_interior_iff_mem_nhds.mpr hS, h.mono interior_subset⟩

theorem coordinate_le_iteratedFDeriv (α : Weighted.Index) (hf : ContDiffAt ℝ ∞ f y) :
    ‖directional (coordinateDirections α) f y‖ ≤ ‖iteratedFDeriv ℝ (Weighted.degree α) f y‖ := by
  let vs := coordinateDirections α
  obtain ⟨U, hU, hy, hd⟩ := finite_neighbourhood vs.length hf
  have he := directional_eq_iteratedFDeriv hU hd le_rfl vs.get hy
  rw [List.ofFn_get] at he
  have hnorm (i : Fin vs.length) : ‖vs.get i‖ = 1 := by
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp (vs.get_mem i)
    rw [(List.mem_replicate.mp hj).2]
    exact norm_axis j
  change ‖directional vs f y‖ ≤ _
  rw [he, show Weighted.degree α = vs.length from (coordinateDirections_length α).symm]
  simpa only [hnorm, Finset.prod_const_one, mul_one] using
    (iteratedFDeriv ℝ vs.length f y).le_opNorm vs.get

theorem string_eq_coordinate {i : ℕ} (σ : Weighted.StringIndex i)
    (hf : ContDiffAt ℝ ∞ f y) :
    iteratedFDeriv ℝ i f y (axis ∘ σ) =
      directional (coordinateDirections (Weighted.multiplicity σ)) f y := by
  obtain ⟨U, hU, hy, hd⟩ := finite_neighbourhood i hf
  have he := directional_eq_iteratedFDeriv hU hd le_rfl (axis ∘ σ) hy
  dsimp only at he
  rw [← he, ← List.map_ofFn]
  exact directional_perm hU hd (by simp) (coordinateDirections_perm (List.ofFn σ)) hy

theorem iteratedFDeriv_le_coordinate (m : ℕ) {i : ℕ} (hi : i ≤ m)
    (hf : ContDiffAt ℝ ∞ f y) :
    ‖iteratedFDeriv ℝ i f y‖ ≤
      (3 : ℝ) ^ m * Real.sqrt (∑ α : Weighted.JetIndex m,
        ‖directional (coordinateDirections α.val) f y‖ ^ 2) := by
  let a := fun α : Weighted.JetIndex m => ‖directional (coordinateDirections α.val) f y‖
  let C := Real.sqrt (∑ α, a α ^ 2)
  have hc : 0 ≤ C := Real.sqrt_nonneg _
  have bound (σ : Fin i → Fin 3) : ‖iteratedFDeriv ℝ i f y (axis ∘ σ)‖ ≤ C := by
    let α : Weighted.JetIndex m := ⟨Weighted.multiplicity σ, Weighted.mem_indices.mpr
      ((Weighted.degree_multiplicity σ).trans_le hi)⟩
    rw [string_eq_coordinate σ hf]
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun β => a β ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ α))
  refine (opNorm_le_sum_coords _).trans ?_
  calc
    _ ≤ ∑ _ : Fin i → Fin 3, C := Finset.sum_le_sum fun σ _ => bound σ
    _ = (3 : ℝ) ^ i * C := by simp
    _ ≤ (3 : ℝ) ^ m * C := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hi) hc

end Curvature.Extension.Ball
