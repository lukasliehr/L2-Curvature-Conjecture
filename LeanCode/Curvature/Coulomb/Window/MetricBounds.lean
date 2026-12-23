import Curvature.Calculus.DeterminantComparison

/-!
# Matrix comparison and volume density

Lemma `st:fd040-2:metric-bounds`. The determinant bounds are those of the determinant
comparison. The column `G eᵢ` of the inverse has length at most `λ`, because its metric
square is its own entry `i`.
-/

open Matrix
noncomputable section

namespace Curvature.Coulomb.Window

variable {g : Matrix (Fin 3) (Fin 3) ℝ} {L : ℝ}

theorem metric_det_pos (hs : g.IsSymm) (hL : 1 ≤ L)
    (h : ∀ v : Fin 3 → ℝ, L⁻¹ * (∑ i, v i ^ 2) ≤ v ⬝ᵥ g *ᵥ v ∧
      v ⬝ᵥ g *ᵥ v ≤ L * ∑ i, v i ^ 2) : 0 < g.det := by
  have hb := (DeterminantComparison.cartesian hs hL h).2.2.1
  exact Real.sqrt_pos.mp ((Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _).trans_le hb)

theorem metric_bounds (hs : g.IsSymm) (hL : 1 ≤ L)
    (h : ∀ v : Fin 3 → ℝ, L⁻¹ * (∑ i, v i ^ 2) ≤ v ⬝ᵥ g *ᵥ v ∧
      v ⬝ᵥ g *ᵥ v ≤ L * ∑ i, v i ^ 2) :
    0 < g.det ∧ √(∑ i, ∑ j, g⁻¹ i j ^ 2) ≤ √3 * L ∧
      L ^ (-(3:ℝ)/2) ≤ √g.det ∧ √g.det ≤ L ^ (3/2:ℝ) := by
  have hd := metric_det_pos hs hL h
  have hp : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨_,_,hl,hu⟩ := DeterminantComparison.cartesian hs hL h
  refine ⟨hd,?_,hl,hu⟩
  have hu' : IsUnit g.det := hd.ne'.isUnit
  have hc (j : Fin 3) : ∑ i, g⁻¹ i j ^ 2 ≤ L ^ 2 := by
    let v : Fin 3 → ℝ := fun i => g⁻¹ i j
    have hv : g *ᵥ v = Pi.single j 1 := by
      have hh : g⁻¹ *ᵥ Pi.single j 1 = v := by
        rw [mulVec_single_one]
        rfl
      rw [← hh,mulVec_mulVec,mul_nonsing_inv g hu',one_mulVec]
    have h₁ := (h v).1
    rw [hv,dotProduct_single_one] at h₁
    set S := ∑ i, v i ^ 2 with hS
    have h₂ : v j ^ 2 ≤ S :=
      Finset.single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    have h₀ : 0 ≤ S := (sq_nonneg _).trans h₂
    have h₃ : S ≤ L * v j := by
      have := mul_le_mul_of_nonneg_left h₁ hp.le
      rwa [← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul] at this
    have h₄ : S * S ≤ L ^ 2 * S := by
      calc S * S ≤ (L * v j) * (L * v j) := mul_le_mul h₃ h₃ h₀ (h₀.trans h₃)
        _ = L ^ 2 * v j ^ 2 := by ring
        _ ≤ L ^ 2 * S := mul_le_mul_of_nonneg_left h₂ (sq_nonneg L)
    rcases h₀.eq_or_lt with he | he
    · change S ≤ _
      rw [← he]
      positivity
    · exact le_of_mul_le_mul_right h₄ he
  rw [Finset.sum_comm]
  calc √(∑ j, ∑ i, g⁻¹ i j ^ 2) ≤ √(3 * L ^ 2) := by
        refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun j _ => hc j).trans_eq ?_)
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        rfl
    _ = √3 * L := by rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq hp.le]

end Curvature.Coulomb.Window
