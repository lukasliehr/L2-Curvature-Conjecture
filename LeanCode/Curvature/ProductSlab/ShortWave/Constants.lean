import Curvature.ProductSlab.Atoms.Represented
import Curvature.ProductSlab.Completed.Chart

/-!
# The constant of the graph energy and signed atoms

For Theorem `st:a25-short-atoms:wave`. The constant is `(C_h + 2√2C_i(1+C_{K_band}))max(1,√2M_n)`
with `C_h = C_f(1+3(3+2K))`. It is an explicit function of `K`, `K_band`, `C_i` and `M_n` which is
increasing in `C_i` and `M_n`. The three bounds for the energy, the mixed norm and the budget add up
to it for both forms of the source term.
-/

open scoped ENNReal
noncomputable section

namespace Curvature.ProductSlab

open FixedPhase (atomConstant geometric geometric_nonneg)

/-- The constant `C_h = C_f(1+3(3+2K))` of the energy. -/
def entryConstant (K : ℝ) : ℝ := chartConstant K * (1 + 3 * (3 + 2 * K))

/-- The constant `C = (C_h + 2√2C_i(1+C_{K_band}))max(1,√2M_n)`. -/
def shortWaveConstant (K Kb Ci Mn : ℝ) : ℝ :=
  (entryConstant K + 2 * √2 * Ci * (1 + atomConstant Kb)) * max 1 (√2 * Mn)

theorem atomConstant_nonneg (Kb : ℝ) : 0 ≤ atomConstant Kb :=
  (mul_nonneg (by positivity) (geometric_nonneg (by norm_num))).trans (le_max_right _ _)

theorem entryConstant_nonneg {K : ℝ} (hK : 1 ≤ K) : 0 ≤ entryConstant K :=
  mul_nonneg (zero_le_one.trans (one_le_chartConstant hK)) (by linarith)

/-- The constant is increasing in `C_i` and `M_n`. -/
theorem shortWaveConstant_mono {K Kb Ci Ci' Mn Mn' : ℝ} (hK : 1 ≤ K) (h₀ : 0 ≤ Ci')
    (h₁ : Ci ≤ Ci') (h₂ : Mn ≤ Mn') :
    shortWaveConstant K Kb Ci Mn ≤ shortWaveConstant K Kb Ci' Mn' := by
  have ha := atomConstant_nonneg Kb
  have he := entryConstant_nonneg hK
  unfold shortWaveConstant
  gcongr

/-- The sum of the bounds of the energy E, the mixed norm X and the budget Q. -/
theorem wave_sum {Ch Ci Ck Mn : ℝ} (h₁ : 0 ≤ Ch) (h₂ : 0 ≤ Ci) (h₃ : 0 ≤ Ck) (h₄ : 1 ≤ Mn)
    {E X Q c b T : ℝ≥0∞} (hE : E ≤ ENNReal.ofReal Ch * (c + b)) (hX : X ≤ ENNReal.ofReal Ck * Q)
    (hQ : Q ≤ ENNReal.ofReal (2 * √2 * Ci) * (c + ENNReal.ofReal Mn * b))
    (hT : c + ENNReal.ofReal Mn * b ≤ ENNReal.ofReal (max 1 (√2 * Mn)) * T) :
    E + X + Q ≤
      ENNReal.ofReal ((Ch + 2 * √2 * Ci * (1 + Ck)) * max 1 (√2 * Mn)) * T := by
  have hm : 0 ≤ max 1 (√2 * Mn) := zero_le_one.trans (le_max_left _ _)
  have hb : c + b ≤ ENNReal.ofReal (max 1 (√2 * Mn)) * T :=
    (add_le_add_right (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr h₄)) _).trans hT
  have hC : ENNReal.ofReal ((Ch + 2 * √2 * Ci * (1 + Ck)) * max 1 (√2 * Mn)) =
      (ENNReal.ofReal Ch + ENNReal.ofReal (2 * √2 * Ci) * (1 + ENNReal.ofReal Ck)) *
        ENNReal.ofReal (max 1 (√2 * Mn)) := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add h₁ (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * √2 * Ci),ENNReal.ofReal_add zero_le_one h₃,
      ENNReal.ofReal_one]
  rw [hC]
  set m := ENNReal.ofReal (max 1 (√2 * Mn)) * T with hm'
  have hQ' := hQ.trans (mul_le_mul_right hT _)
  calc E + X + Q ≤ ENNReal.ofReal Ch * m +
        ENNReal.ofReal Ck * (ENNReal.ofReal (2 * √2 * Ci) * m) +
          ENNReal.ofReal (2 * √2 * Ci) * m :=
        add_le_add (add_le_add (hE.trans (mul_le_mul_right hb _))
          (hX.trans (mul_le_mul_right hQ' _))) hQ'
    _ = _ := by
        rw [hm']
        ring

/-- The two source terms, for `b ≤ √2 j`. -/
theorem source_terms {Mn : ℝ} (h : 1 ≤ Mn) {c b j : ℝ≥0∞} (hb : b ≤ ENNReal.ofReal √2 * j) :
    c + ENNReal.ofReal Mn * b ≤ ENNReal.ofReal (max 1 (√2 * Mn)) * (c + b) ∧
      c + ENNReal.ofReal Mn * b ≤ ENNReal.ofReal (max 1 (√2 * Mn)) * (c + j) := by
  have h₁ : (1:ℝ≥0∞) ≤ ENNReal.ofReal (max 1 (√2 * Mn)) :=
    ENNReal.one_le_ofReal.mpr (le_max_left _ _)
  have h₂ : Mn ≤ √2 * Mn := le_mul_of_one_le_left (zero_le_one.trans h)
    (Real.one_le_sqrt.mpr one_le_two)
  constructor
  · rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left' h₁)
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (h₂.trans (le_max_right _ _))) _)
  · rw [mul_add]
    refine add_le_add (le_mul_of_one_le_left' h₁) ((mul_le_mul_right hb _).trans ?_)
    rw [← mul_assoc,← ENNReal.ofReal_mul (zero_le_one.trans h),mul_comm Mn]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _

end Curvature.ProductSlab
