import Curvature.Analysis.MatrixEstimates
import Curvature.Calculus.MetricSpectrum
import Curvature.ReferenceLapse.Flat

/-!
# The chart tolerance and the flux matrix

For `st:reference-lapse:differentiated:estimates`. The tolerance `δ_*` uses the constants of
`st:reference-lapse:differentiated:flat`. If a metric matrix `g` differs from the identity by at
most `δ ≤ 1/20` in operator norm, its eigenvalues lie in `[1-δ,1+δ]`, and `√(det g) g⁻¹` has the
eigenvalues `√(det g)/λᵢ` on the same basis, so it differs from the identity by at most `10δ`.
-/

open Matrix Set
open scoped Real RealInnerProductSpace
noncomputable section

namespace Curvature.ReferenceLapse
open Elliptic.CZ (one_le_C)

/-- The largest of the constants in the chart tolerance. -/
def chartCost : ℝ := max 1 (max (Q 2) (max (Q 3) (max (H 2) (max (H (3/2)) (H 3)))))

/-- The chart tolerance `δ_* = (20 max{1,Q₂,Q₃,H₂,H_{3/2},H₃})⁻¹`. -/
def chartTolerance : ℝ := (20 * chartCost)⁻¹

theorem one_le_chartCost : 1 ≤ chartCost := le_max_left _ _

theorem chartTolerance_pos : 0 < chartTolerance :=
  inv_pos.mpr (mul_pos (by norm_num) (zero_lt_one.trans_le one_le_chartCost))

theorem chartTolerance_le : chartTolerance ≤ 1/20 := by
  refine (inv_anti₀ (by norm_num : (0:ℝ) < 20) ?_).trans_eq (by norm_num)
  linarith [one_le_chartCost]

theorem tolerance_mul {q : ℝ} (h : q ≤ chartCost) : 10 * chartTolerance * q ≤ 1/2 := by
  have hc : 0 < chartCost := zero_lt_one.trans_le one_le_chartCost
  calc
    _ ≤ 10 * chartTolerance * chartCost :=
      mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) chartTolerance_pos.le)
    _ = 1/2 := by
      rw [chartTolerance]
      field_simp
      norm_num

theorem Q_two_le : Q 2 ≤ chartCost := (le_max_left _ _).trans (le_max_right _ _)
theorem Q_three_le : Q 3 ≤ chartCost :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The quotient of the density and one eigenvalue. -/
theorem quotient_close {δ a b c : ℝ} (hδ : δ ≤ 1/20) (ha : |a-1| ≤ δ) (hb : |b-1| ≤ δ)
    (hc : |c-1| ≤ δ) : |√(a*b*c) / a - 1| ≤ 10 * δ := by
  have h₀ : 0 ≤ δ := (abs_nonneg _).trans ha
  obtain ⟨a₁,a₂⟩ := abs_le.mp ha
  obtain ⟨b₁,b₂⟩ := abs_le.mp hb
  obtain ⟨c₁,c₂⟩ := abs_le.mp hc
  have hp : 0 < a := by linarith
  have hb₀ : 0 < b := by linarith
  have hc₀ : 0 < c := by linarith
  have h₁ : √(a*b*c) ≤ (1+10*δ) * a := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have h₂ : b*c ≤ (1+δ)*(1+δ) := mul_le_mul (by linarith) (by linarith) hc₀.le (by linarith)
    have h₃ : (1+δ)*(1+δ) ≤ (1+10*δ)^2 * (1-δ) := by nlinarith [mul_nonneg h₀ h₀]
    have h₄ : (1+10*δ)^2 * (1-δ) ≤ (1+10*δ)^2 * a :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    calc
      a*b*c = a * (b*c) := mul_assoc _ _ _
      _ ≤ a * ((1+10*δ)^2 * a) := mul_le_mul_of_nonneg_left (h₂.trans (h₃.trans h₄)) hp.le
      _ = _ := by ring
  have h₂ : (1-10*δ) * a ≤ √(a*b*c) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h₂ : (1-δ)*(1-δ) ≤ b*c := mul_le_mul (by linarith) (by linarith) (by linarith) hb₀.le
    have h₃ : (1-10*δ)^2 * (1+δ) ≤ (1-δ)*(1-δ) := by
      nlinarith [mul_nonneg h₀ h₀,mul_nonneg h₀ (sub_nonneg.mpr hδ),
        mul_nonneg (mul_nonneg h₀ h₀) (sub_nonneg.mpr hδ)]
    have h₄ : (1-10*δ)^2 * a ≤ (1-10*δ)^2 * (1+δ) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    calc
      _ = a * ((1-10*δ)^2 * a) := by ring
      _ ≤ a * (b*c) := mul_le_mul_of_nonneg_left (h₄.trans (h₃.trans h₂)) hp.le
      _ = _ := (mul_assoc _ _ _).symm
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add,← sub_le_iff_le_add,le_div_iff₀ hp]
    exact h₂
  · rw [sub_le_iff_le_add',div_le_iff₀ hp]
    exact h₁

/-- The flux matrix of a metric matrix near the identity. -/
theorem flux_close {g : Matrix (Fin 3) (Fin 3) ℝ} (hs : g.IsSymm) {δ : ℝ} (hδ : δ ≤ 1/20)
    (h : ‖euclideanOperator (g-1)‖ ≤ δ) :
    g.PosDef ∧ ‖euclideanOperator (√g.det • g⁻¹ - 1)‖ ≤ 10 * δ := by
  have hH := isHermitian_iff_isSymm.mpr hs
  let l := hH.eigenvalues
  let e := hH.eigenvectorBasis
  have he : ∀ i, g *ᵥ (e i).ofLp = l i • (e i).ofLp := hH.mulVec_eigenvectorBasis
  have hl (i : Fin 3) : |l i - 1| ≤ δ := by
    have h₁ : euclideanOperator (g-1) (e i) = (l i - 1) • e i := by
      rw [euclideanOperator_apply,Matrix.sub_mulVec,he,Matrix.one_mulVec,sub_smul,one_smul]
      rfl
    have h₂ := (euclideanOperator (g-1)).le_of_opNorm_le h (e i)
    rwa [h₁,norm_smul,e.norm_eq_one,mul_one,mul_one,Real.norm_eq_abs] at h₂
  have hp (i : Fin 3) : 0 < l i := by
    have := (abs_le.mp (hl i)).1
    linarith
  have hP : g.PosDef := hH.posDef_iff_eigenvalues_pos.mpr hp
  have hd : g.det = l 0 * l 1 * l 2 := by
    rw [(MetricSpectrum.determinant_norm he).1,Fin.prod_univ_three]
  have hi (i : Fin 3) : g⁻¹ *ᵥ (e i).ofLp = (l i)⁻¹ • (e i).ofLp := by
    have h₁ : l i • (g⁻¹ *ᵥ (e i).ofLp) = (e i).ofLp := by
      rw [← Matrix.mulVec_smul,← he,Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hP.det_pos.ne'),Matrix.one_mulVec]
    exact (inv_smul_smul₀ (hp i).ne' _).symm.trans (congrArg ((l i)⁻¹ • ·) h₁)
  have hF (i : Fin 3) : (√g.det • g⁻¹ - 1) *ᵥ (e i).ofLp =
      (√g.det / l i - 1) • (e i).ofLp := by
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,hi,smul_smul,Matrix.one_mulVec,sub_smul,one_smul,
      div_eq_mul_inv]
  refine ⟨hP,?_⟩
  have hn := (MetricSpectrum.determinant_norm (l := fun i => √g.det / l i - 1) hF).2
  refine (show ‖euclideanOperator (√g.det • g⁻¹ - 1)‖ = _ from hn).trans_le ?_
  refine Finset.sup'_le _ _ fun i _ => ?_
  rw [hd]
  fin_cases i
  · exact quotient_close hδ (hl 0) (hl 1) (hl 2)
  · change |√(l 0 * l 1 * l 2) / l 1 - 1| ≤ _
    rw [mul_comm (l 0)]
    exact quotient_close hδ (hl 1) (hl 0) (hl 2)
  · change |√(l 0 * l 1 * l 2) / l 2 - 1| ≤ _
    rw [show l 0 * l 1 * l 2 = l 2 * l 0 * l 1 by ring]
    exact quotient_close hδ (hl 2) (hl 0) (hl 1)

end Curvature.ReferenceLapse
