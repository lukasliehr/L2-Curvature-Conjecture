import Curvature.Strichartz.FixedFace.Data

/-!
# Fixed-face data on the common chart

Lemma `st:fd149-1:common-chart`. The fixed-face wave data are data of the common chart on the full
interval, with the same product, frame, phases, faces and constants and with the same positive
weight. The entries above the diagonal give the coefficient condition, and the bounds for scalars
and covectors are those of the slice tensors of rank zero and one.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal
noncomputable section

namespace Curvature.Strichartz.FixedFace.WaveData

open Angular (Space)
open ProductSlab (CommonChart Data chartConstant chartWeight valueSize gradientSize)
open Restart.Completed (covariant length length₂)
open _root_.Curvature.Sobolev.Homogeneous (DotH1)

variable {S : ℝ} {D : Data S} {Λ K ε M η : ℝ}

/-- Lemma `st:fd149-1:common-chart`. The data are data of Definition `st:fm160-1:chart` on
`I = [0,S]` for the same product and phases and the same `Λ, K, ε, M` and `η`. -/
theorem chart (h : WaveData D Λ K ε M η) : CommonChart D D.full Λ K ε M η where
  cut := h.cut
  balance := h.balance
  sections := h.sections
  sobolev := h.sobolev
  eps_nonneg := h.eps_nonneg
  one_le_M := h.one_le_M
  coefficients := h.upper_coefficients
  multiplier := h.multiplier_condition
  threshold := (max_comm _ _).trans_le h.threshold
  small := h.weight_le
  slope := h.slope

/-- The weight of the chart is `η`, its constant is `C = 100(10⁴K²)`, and K is a constant for the
real and complex gradient completions and for compactly supported real covectors. -/
theorem chart_constants (h : WaveData D Λ K ε M η) :
    (chartWeight η : ℝ) = η ∧ chartConstant K = 100 * (10 ^ 4 * K ^ 2) ∧
      ∀ r : D.full.J,
        (∀ u : DotH1 ℝ ℝ, valueSize (D.form D.full r) u ≤
          ENNReal.ofReal K * gradientSize (D.form D.full r) u) ∧
        (∀ u : DotH1 ℂ ℂ, valueSize (D.form D.full r) u ≤
          ENNReal.ofReal K * gradientSize (D.form D.full r) u) ∧
        ∀ U : Space → Space →L[ℝ] ℝ, ContDiff ℝ ∞ U → HasCompactSupport U →
          eLpNorm (fun x => length (D.form D.full r x) (U x)) 6 (D.μ (D.time D.full r)) ≤
            ENNReal.ofReal K * eLpNorm (fun x => length₂ (D.form D.full r x)
              (covariant (D.form D.full r) U (fderiv ℝ U) x)) 2 (D.μ (D.time D.full r)) :=
  ⟨h.chart.weight_eq.1 h.weight_pos,rfl,fun r =>
    ⟨h.completion r,(h.chart.complex_completion r).1,h.sobolev.covector r⟩⟩

end Curvature.Strichartz.FixedFace.WaveData
