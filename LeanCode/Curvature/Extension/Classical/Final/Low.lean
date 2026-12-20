import Curvature.Extension.Classical.Low
import Curvature.Extension.Classical.Boundary.Assembly.Fields

/-!
# The threshold and the two low-order inequalities

Items (2) and (4) of `repair:classical-extension:theorem`. All higher
orders share this threshold. The two norms are added before using the
explicit constant twice the product of the low and supremum constants.
-/

open Filter MeasureTheory Metric Set Curvature.Extension.Selection
open Curvature.Hilbert.ImplicitBall (pair)
open scoped ContDiff ENNReal
noncomputable section

namespace Curvature.Extension.Classical.Final

open Boundary Residual Low
open scoped Curvature.Extension.Radial.RightInverse
attribute [local instance] inputSpace correctionReal pairReal sourceReal paramSpace
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 600000

def extensionConstant (C : ℝ) : ℝ := 2 * supConstant * C

def dataThreshold (δ₀ C σ : ℝ) : ℝ := min δ₀ (min (2 * 4 * 1 * supConstant * C)⁻¹ σ)

theorem extensionConstant_ge {C : ℝ} (hc : 1 ≤ C) : 2 ≤ extensionConstant C := by
  unfold extensionConstant
  nlinarith [supConstant_ge_one, mul_le_mul_of_nonneg_left hc supConstant_pos.le]

theorem dataThreshold_range {δ₀ C σ : ℝ} (h₀ : 0 < δ₀) (h₁ : δ₀ ≤ 1) (hc : 1 ≤ C)
    (hσ : 0 < σ) : dataThreshold δ₀ C σ ∈ Ioc (0 : ℝ) 1 := by
  have hp := supConstant_pos
  exact ⟨lt_min h₀ (lt_min (by positivity) hσ), (min_le_left _ _).trans h₁⟩

theorem dataThreshold_margin {δ₀ C σ : ℝ} (hc : 1 ≤ C) {δ : ℝ}
    (hd : δ ≤ dataThreshold δ₀ C σ) : supConstant * C * δ ≤ (2 * 4 * 1 : ℝ)⁻¹ := by
  have hp := supConstant_pos
  have he := (le_min_iff.mp (le_min_iff.mp hd).2).1
  rw [← one_div, le_div_iff₀ (by positivity)] at he
  norm_num
  linarith

variable {c : Choices} {d : Data} {s : Param → Correction} {C : ℝ}

private theorem slot_bound {u : X → Sym} {j : ℕ} {ν : ℝ} (a : Ordered Sym j ν)
    (hu : u =ᵐ[volume] a.repr) :
    multiNorm ⊤ j ν u ≤ ENNReal.ofReal ‖a‖ := by
  exact (ordered_comparison ⊤ j ν u).1.trans_eq
    ((norms_congr a.mem.1 (on_top hu.symm) ν).2.2.symm.trans (Ordered.norm_eq a).symm)

theorem two_slots {a : P} {u k : X → Sym} (hw : SmoothPair a u k) :
    multiNorm ⊤ 2 (-1/2) u + multiNorm ⊤ 1 (-3/2) k ≤ ENNReal.ofReal (2 * ‖a‖) := by
  rw [two_mul, ENNReal.ofReal_add (norm_nonneg a) (norm_nonneg a)]
  exact add_le_add
    ((slot_bound a.fst hw.upper_ae).trans (ENNReal.ofReal_le_ofReal (WithLp.norm_fst_le _ a)))
    ((slot_bound a.snd hw.lower_ae).trans (ENNReal.ofReal_le_ofReal (WithLp.norm_snd_le _ a)))

theorem low_estimates (w : Fields c d s) (hc : 1 ≤ C)
    (hl : ‖w.z‖ + ‖J w.y‖ ≤ C * d.δ.toReal) :
    multiNorm ⊤ 2 (-1/2) (fun x => w.g x - eSym) + multiNorm ⊤ 1 (-3/2) w.k ≤
      ENNReal.ofReal (extensionConstant C) * d.δ ∧
    ∀ x, p x ^ (1 / 2 : ℝ) * ‖w.g x - eSym‖ ≤ extensionConstant C * d.δ.toReal := by
  have hp := (by norm_num : (0 : ℝ) ≤ 2).trans (extensionConstant_ge hc)
  have he := (le_add_of_nonneg_left (norm_nonneg w.z)).trans hl
  have h₀ := ENNReal.toReal_nonneg (a := d.δ)
  constructor
  · apply (two_slots w.joined_rep).trans
    have hh : 2 * ‖J w.y‖ ≤ extensionConstant C * d.δ.toReal := by
      unfold extensionConstant
      have hh := mul_le_mul_of_nonneg_right supConstant_ge_one
        (mul_nonneg (zero_le_one.trans hc) h₀)
      linarith
    exact (ENNReal.ofReal_le_ofReal hh).trans_eq
      (by rw [ENNReal.ofReal_mul hp, ENNReal.ofReal_toReal d.δ_finite.ne])
  intro x
  have h₁ := metric_decay (c := c) (d := d) (z := w.z) hl x
  refine h₁.trans ?_
  unfold extensionConstant
  linarith [mul_nonneg (mul_nonneg supConstant_pos.le (zero_le_one.trans hc)) h₀]

end Curvature.Extension.Classical.Final
