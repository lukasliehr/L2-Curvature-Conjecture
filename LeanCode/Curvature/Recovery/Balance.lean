import Curvature.Geometry.ComparableCoordinates
import Curvature.Sequence.InitialHierarchy

/-!
# Balancing products of initial budgets

Lemma `st:a25-cap-data:balance`. The interpolated budgets are `D_r ≤ L D₀ R^{r/j}` with
`R = D_j/D₀ ≥ 1`. The exponents of a product add up to at most one, so any number of factors
costs one power of `R`. The factor `D₀` appears with the integer exponent `l-1`, which is
`-1` for the empty product.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Recovery

section Powers

variable {u : ℕ → ℝ} {j : ℕ} {L M : ℝ}

/-- Interpolated bounds in terms of the ratio of the extreme budgets. -/
theorem ratio_bound (h₀ : 0 < u 0) (hp : 0 < u j) {r : ℕ}
    (h : u r ≤ L * u 0 ^ (1-(r:ℝ)/j) * u j ^ ((r:ℝ)/j)) :
    u r ≤ L * u 0 * (u j/u 0) ^ ((r:ℝ)/j) := by
  refine h.trans_eq ?_
  rw [Real.div_rpow hp.le h₀.le,Real.rpow_sub h₀,Real.rpow_one]
  have : u 0 ^ ((r:ℝ)/j) ≠ 0 := (Real.rpow_pos_of_pos h₀ _).ne'
  field_simp

/-- A product of `l` interpolated bounds whose indices have sum at most `j`. -/
theorem balance_product (hL : 0 ≤ L) (hM : 0 ≤ M) (h₀ : 0 < u 0)
    (hu : u 0 ≤ u j) (hn : ∀ r, 0 ≤ u r)
    (h : ∀ r ≤ j, u r ≤ L * u 0 ^ (1-(r:ℝ)/j) * u j ^ ((r:ℝ)/j))
    {l : ℕ} (i : Fin l → ℕ) (hi : ∑ ν, i ν ≤ j) :
    ∏ ν, (M * u (i ν)) ≤ (M * L) ^ l * u 0 ^ ((l:ℤ)-1) * u j := by
  have hp := h₀.trans_le hu
  have hR : 1 ≤ u j/u 0 := (one_le_div h₀).mpr hu
  have hR₀ := zero_lt_one.trans_le hR
  have hij (ν) : i ν ≤ j :=
    (Finset.single_le_sum (fun μ _ => Nat.zero_le (i μ)) (Finset.mem_univ ν)).trans hi
  have he : ∏ ν, (u j/u 0) ^ ((i ν:ℝ)/j) ≤ u j/u 0 := by
    rw [← Real.rpow_sum_of_pos hR₀,← Finset.sum_div,← Nat.cast_sum]
    refine (Real.rpow_le_rpow_of_exponent_le hR ?_).trans_eq (Real.rpow_one _)
    exact div_le_one_of_le₀ (Nat.cast_le.mpr hi) (Nat.cast_nonneg j)
  calc ∏ ν, (M * u (i ν))
      ≤ ∏ ν, (M * L * u 0 * (u j/u 0) ^ ((i ν:ℝ)/j)) := by
        refine Finset.prod_le_prod (fun ν _ => mul_nonneg hM (hn _)) fun ν _ => ?_
        calc M * u (i ν) ≤ M * (L * u 0 * (u j/u 0) ^ ((i ν:ℝ)/j)) :=
              mul_le_mul_of_nonneg_left (ratio_bound h₀ hp (h _ (hij ν))) hM
          _ = _ := by ring
    _ = (M * L) ^ l * u 0 ^ l * ∏ ν, (u j/u 0) ^ ((i ν:ℝ)/j) := by
        rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin,mul_pow]
    _ ≤ (M * L) ^ l * u 0 ^ l * (u j/u 0) := by gcongr
    _ = (M * L) ^ l * u 0 ^ ((l:ℤ)-1) * u j := by
        rw [zpow_sub_one₀ h₀.ne',zpow_natCast]
        ring

end Powers

namespace Balance

open Tensor MetricWeights
open Sequence.InitialHierarchy (D D_lower D_mono D_real L interpolation one_le_L term
  term_adjacent)

local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "S" => 𝓘(ℝ,X)
local notation "b₀" => Initial.basis

/-- The larger constant `(2j+3) 3^{j²/16}`. -/
def constant (j : ℕ) : ℝ := (2*j+3) * (3:ℝ) ^ ((j:ℝ)^2/16)

theorem L_le_constant (j : ℕ) : L j ≤ constant j := by
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : (0:ℝ) ≤ j := Nat.cast_nonneg j
  linarith

variable {g : BilinearField S X} (hg : IsRiemannian S g) {k : Field X X 0 2}
  (hk : RegularOn b₀ ∞ k univ) {Λ η : ℝ}

/-- **Lemma** `st:a25-cap-data:balance`. The two-tensor need not be symmetric. The constant `K`
is any number at least `L_j = (j+1) 3^{j²/16}`, in particular `(2j+3) 3^{j²/16}`. -/
theorem balance (hΛ : 1 ≤ Λ) (h : Comparable g Λ) (hη : 0 < η) :
    @CompleteSpace X hg.metric.toUniformSpace ∧ hg.LengthComplete ∧
    ∀ j, 1 ≤ j → D hg hk η j < ⊤ → ∀ K, L j ≤ K →
      (∀ r ≤ j, (D hg hk η r).toReal ≤ K * (D hg hk η 0).toReal ^ (1-(r:ℝ)/j) *
        (D hg hk η j).toReal ^ ((r:ℝ)/j)) ∧
      ∀ (l : ℕ) (M : ℝ), 1 ≤ M → ∀ i : Fin l → ℕ, ∑ ν, i ν ≤ j →
        ∏ ν, (M * (D hg hk η (i ν)).toReal) ≤
          (M * K) ^ l * (D hg hk η 0).toReal ^ ((l:ℤ)-1) * (D hg hk η j).toReal := by
  obtain ⟨-,-,hs,-,hc⟩ := ComparableCoordinates.complete hg hΛ h
  refine ⟨hs,hc,fun j hj hf K hK => ?_⟩
  have hf' : ∀ r ≤ j, D hg hk η r < ⊤ := fun r hr => (D_mono hg hk η hr).trans_lt hf
  have hn : ∀ i, 0 ≤ (term hg hk i).toReal := fun _ => ENNReal.toReal_nonneg
  have hd {r} (hr : r ≤ j) := D_real hg hk hη.le hf' hr
  have hb : ∀ r ≤ j, (D hg hk η r).toReal ≤ K * (D hg hk η 0).toReal ^ (1-(r:ℝ)/j) *
      (D hg hk η j).toReal ^ ((r:ℝ)/j) := fun r hr => by
    refine LE.le.trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
    rw [hd hr,hd (Nat.zero_le j),hd le_rfl]
    exact interpolation hη.le hn (term_adjacent hg hk hf' hc) hj le_rfl hr
  refine ⟨hb,fun l M hM i hi => ?_⟩
  have h₀ : 0 < (D hg hk η 0).toReal := hη.trans_le
    ((ENNReal.ofReal_le_iff_le_toReal (hf' 0 (Nat.zero_le j)).ne).mp (D_lower hg hk η 0))
  exact balance_product (u := fun r => (D hg hk η r).toReal)
    (zero_le_one.trans ((one_le_L j).trans hK)) (zero_le_one.trans hM) h₀
    (ENNReal.toReal_mono hf.ne (D_mono hg hk η (Nat.zero_le j)))
    (fun _ => ENNReal.toReal_nonneg) hb i hi

end Balance

end Curvature.Recovery
