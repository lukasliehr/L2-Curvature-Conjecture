import Curvature.Optical.Alignment.Gradients.Blocks

/-!
# One row of the component gradient

The contractions in the identity of Lemma `st:fd115-3:component-identity`, multiplied by a cutoff.
Each term is a list of finite block norm times one or two coefficients with slices in
`L^∞ ∩ H¹`. The two factors are applied one after the other, so that no product of coefficients has
to be differentiated.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Alignment

open Massive.Multiplier (cost)
open Sharp (Cutoff)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-- The factor of one or two multiplications by coefficients of size k. -/
def rowFactor (k : ℝ) : ℝ := (1 + cost * k) ^ 2

variable {C : Cutoff} {S k : ℝ} {M : ℝ≥0∞}

theorem rowFactor_one_le (hk : 0 ≤ k) : 1 ≤ rowFactor k := by
  have h : 0 ≤ cost * k := mul_nonneg Massive.Multiplier.cost_pos.le hk
  unfold rowFactor
  nlinarith

namespace BlockBound
variable {h : ℝ × R₂ → ℝ} {b c : ℝ × R₂ → ℝ}

/-- One coefficient. -/
theorem once (H : BlockBound C S h M) (hk : 0 ≤ k) (hb : SliceCoefficient S b k) :
    BlockBound C S (fun z => b z * h z) (ENNReal.ofReal (rowFactor k) * M) := by
  have h₀ : 0 ≤ cost * k := mul_nonneg Massive.Multiplier.cost_pos.le hk
  refine (H.mul hb).mono (mul_le_mul_left ?_ _)
  rw [← ENNReal.ofReal_mul Massive.Multiplier.cost_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold rowFactor
  nlinarith

/-- Two coefficients. -/
theorem twice (H : BlockBound C S h M) (hk : 0 ≤ k) (hb : SliceCoefficient S b k)
    (hc : SliceCoefficient S c k) :
    BlockBound C S (fun z => b z * (c z * h z)) (ENNReal.ofReal (rowFactor k) * M) := by
  have h₀ : 0 ≤ cost * k := mul_nonneg Massive.Multiplier.cost_pos.le hk
  refine ((H.mul hc).mul hb).mono ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul Massive.Multiplier.cost_pos.le,← ENNReal.ofReal_mul h₀]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  unfold rowFactor
  nlinarith

end BlockBound

/-- The cutoff is distributed over the factors, where the second one is one on the support of the
first. -/
theorem cut_row {ϑ ϑ' : ℝ} (h : ϑ * ϑ' = ϑ) (q κ n W₀ : ℝ) (E G ζ W χ₁ χ₂ : Fin 2 → ℝ)
    (F w : Fin 3 → ℝ) (A : Fin 3 → Fin 3 → ℝ) :
    ϑ * (∑ b, E b * G b - q * κ - ∑ b, W₀ * (E b * ζ b) -
      (∑ b, W b * (n * χ₁ b) + ∑ b, W b * (n * χ₂ b)) +
        ∑ I : Fin 3 × Fin 3, F I.1 * (w I.2 * A I.1 I.2)) =
    ∑ b, ϑ * E b * (ϑ' * G b) - ϑ * q * κ - ∑ b, ϑ' * W₀ * (ϑ * E b * ζ b) -
      (∑ b, ϑ' * W b * (ϑ * n * χ₁ b) + ∑ b, ϑ' * W b * (ϑ * n * χ₂ b)) +
        ∑ I : Fin 3 × Fin 3, ϑ' * F I.1 * (ϑ * w I.2 * A I.1 I.2) := by
  have h₁ (x y : ℝ) : ϑ * x * (ϑ' * y) = ϑ * (x * y) := by linear_combination x * y * h
  have h₂ (x y z : ℝ) : ϑ' * x * (ϑ * y * z) = ϑ * (x * (y * z)) := by
    linear_combination x * y * z * h
  simp only [h₁,h₂,← Finset.mul_sum]
  ring

/-- The eighteen terms of one row of the cut gradient of a component. -/
theorem row_blocks (hk : 0 ≤ k) {f q n W₀ κ : ℝ × R₂ → ℝ} {E W G ζ χ₁ χ₂ : Fin 2 → ℝ × R₂ → ℝ}
    {F w : Fin 3 → ℝ × R₂ → ℝ} {A : Fin 3 → Fin 3 → ℝ × R₂ → ℝ}
    (hq : SliceCoefficient S q k) (hn : SliceCoefficient S n k) (hW₀ : SliceCoefficient S W₀ k)
    (hE : ∀ b, SliceCoefficient S (E b) k) (hW : ∀ b, SliceCoefficient S (W b) k)
    (hF : ∀ j, SliceCoefficient S (F j) k) (hw : ∀ l, SliceCoefficient S (w l) k)
    (hκ : BlockBound C S κ M) (hG : ∀ b, BlockBound C S (G b) M)
    (hζ : ∀ b, BlockBound C S (ζ b) M) (hχ₁ : ∀ b, BlockBound C S (χ₁ b) M)
    (hχ₂ : ∀ b, BlockBound C S (χ₂ b) M) (hA : ∀ j l, BlockBound C S (A j l) M)
    (hf : ∀ t ∈ Icc 0 S, ∀ y, f (t,y) = ∑ b, E b (t,y) * G b (t,y) - q (t,y) * κ (t,y) -
      ∑ b, W₀ (t,y) * (E b (t,y) * ζ b (t,y)) - (∑ b, W b (t,y) * (n (t,y) * χ₁ b (t,y)) +
        ∑ b, W b (t,y) * (n (t,y) * χ₂ b (t,y))) +
          ∑ I : Fin 3 × Fin 3, F I.1 (t,y) * (w I.2 (t,y) * A I.1 I.2 (t,y))) :
    BlockBound C S f (18 * (ENNReal.ofReal (rowFactor k) * M)) := by
  have t₁ := BlockBound.sum Finset.univ fun b _ => (hG b).once hk (hE b)
  have t₂ := (hκ.once hk hq).neg
  have t₃ := (BlockBound.sum Finset.univ fun b _ => (hζ b).twice hk hW₀ (hE b)).neg
  have t₄ := (BlockBound.sum Finset.univ fun b _ => (hχ₁ b).twice hk (hW b) hn).neg
  have t₅ := (BlockBound.sum Finset.univ fun b _ => (hχ₂ b).twice hk (hW b) hn).neg
  have t₆ := BlockBound.sum (Finset.univ : Finset (Fin 3 × Fin 3)) fun I _ =>
    (hA I.1 I.2).twice hk (hF I.1) (hw I.2)
  refine ((((((t₁.add t₂).add t₃).add t₄).add t₅).add t₆).mono (le_of_eq ?_)).congr
    fun t ht y => ?_
  · simp only [Finset.card_univ,Fintype.card_fin,Fintype.card_prod]
    push_cast
    ring
  · rw [hf t ht y]
    ring

end Curvature.Optical.Alignment
