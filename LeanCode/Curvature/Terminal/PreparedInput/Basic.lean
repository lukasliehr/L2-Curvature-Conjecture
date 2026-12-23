import Curvature.Extension.DatumNorms.Sizes
import Curvature.Initial.Cap.Data
import Curvature.NormalRecord.Buffer
import Curvature.Terminal.PreparedInput.Choices

/-!
# The prepared input and its data

Definition 131.19, `st:fm198-2:prepared`, second part. An input for fixed choices is a cutoff input
of size at most `ε_prep`, zero included. The joined, the physical and the auxiliary pair are those
of the normalized-data theorem in the chart with original variable `4x`. The size `d` of the
physical pair is the weighted sum with weak derivatives, each multi-index counted once. For
positive size the auxiliary pair satisfies (A1) at the constant `C₀^strip`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal

open Initial
open Annulus (CutoffInput Parameters)
open Extension.Classical (X Matrix3 matrixField metricTrace eSym project)
open Extension.DatumNorms (bufferSize datumSize)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The buffer sizes of the matrices of a smooth symmetric pair are its weighted sums. -/
theorem buffer_matrices {G K : X → Extension.Classical.Sym} (hG : ContDiff ℝ ∞ G)
    (hK : ContDiff ℝ ∞ K) (j : ℕ) :
    datumSize bufferSize (matrixField G) (matrixField K) j = Physical.sum (j+2) G K := by
  have hg : ContDiff ℝ ∞ fun x => G x - eSym := hG.sub contDiff_const
  have he : (fun x => matrixField G x - Extension.DatumNorms.euclidean) =
      fun x => Extension.Classical.symEntries (G x - eSym) := by
    funext x
    rw [map_sub]
    exact congrArg (matrixField G x - ·) Extension.Classical.entries_e.symm
  have h₁ : ContDiff ℝ ∞ fun x => Extension.Classical.symEntries (G x - eSym) :=
    Extension.Classical.symEntries.toContinuousLinearMap.contDiff.comp hg
  have h₂ : ContDiff ℝ ∞ (matrixField K) :=
    Extension.Classical.symEntries.toContinuousLinearMap.contDiff.comp hK
  rw [Physical.sum_eq hG hK]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine (congrArg (fun F => bufferSize F (j+2) (-1/2)) he).trans ?_
    exact (NormalRecord.bufferSize_eq h₁ _ _).trans
      (NormalRecord.weightedSum_isometry Extension.Classical.symEntries hg _ _)
  · exact (NormalRecord.bufferSize_eq h₂ _ _).trans
      (NormalRecord.weightedSum_isometry Extension.Classical.symEntries hK _ _)

/-- **Definition** `st:fm198-2:prepared`, the input. It is a cutoff input, that is a pair on an open
neighbourhood of the closed unit ball with the three constraints there, of size
`0 ≤ ε ≤ ε_prep`. -/
structure PreparedInput (P : InputChoices p) where
  input : CutoffInput p
  small : input.d.η.toReal ≤ P.εprep

namespace PreparedInput
variable {P : InputChoices p} (D : PreparedInput P)

/-- The size `ε = ‖g_in - e‖_{H²(B₁)} + ‖k_in‖_{H¹(B₁)}`. -/
abbrev ε : ℝ := D.input.d.η.toReal

/-- The joined metric `g_o`. -/
abbrev joinedMetric : X → Matrix3 := D.input.g₀

/-- The joined second form `k_o`. -/
abbrev joinedSecond : X → Matrix3 := D.input.k₀

/-- The physical metric `g₀(x) = g_o(4x)`. -/
abbrev g₀ : X → Matrix3 := D.input.h

/-- The physical second form `k₀(x) = 4k_o(4x)`. -/
abbrev k₀ : X → Matrix3 := D.input.l

/-- The auxiliary metric `e + χ(4x)(g₀ - e)`. -/
abbrev auxMetric : X → Matrix3 := D.input.g

/-- The auxiliary second form, the trace-free part of `χ(4x)k₀` for the auxiliary metric. -/
abbrev auxSecond : X → Matrix3 := D.input.k

/-- A pair on a neighbourhood of the closed unit ball of size at most `ε_prep` is an input. -/
def ofInput (d : Annulus.Input) (h : d.η ≤ ENNReal.ofReal P.εprep) : PreparedInput P where
  input := ⟨d,h.trans (ENNReal.ofReal_le_ofReal P.εprep_le.1)⟩
  small := (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal P.εprep_pos.le)

/-- The reversed input `(g_in,-k_in)`. -/
def reversed : PreparedInput P where
  input := D.input.reversed
  small := by
    change D.input.d.reversed.η.toReal ≤ _
    rw [D.input.d.eta_reversed]
    exact D.small

/-- The size is finite and is the sum of the two square-sum norms on the unit ball. -/
theorem size_eq :
    ENNReal.ofReal D.ε = D.input.d.η ∧
    D.input.d.η = Cap.integer (Weighted.vol (Extension.Classical.B 1)) 2
        (fun x => D.input.d.g x - eSym) +
      Cap.integer (Weighted.vol (Extension.Classical.B 1)) 1 D.input.d.k :=
  ⟨ENNReal.ofReal_toReal D.input.d.finite.ne,Cap.input_size D.input⟩

/-- The size lies in `[0,ε_prep]` and below each of the four thresholds. -/
theorem size_mem : D.ε ∈ Icc (0:ℝ) P.εprep ∧ D.ε ≤ p.η₁ ∧ D.ε ≤ P.ε₁ ∧
    D.ε ≤ P.witness.εb ∧ D.ε ≤ P.witness.εgeom ∧ D.ε ≤ 1 :=
  have h := P.le_εprep_iff.mp D.small
  ⟨⟨ENNReal.toReal_nonneg,D.small⟩,h.1,h.2.1,h.2.2.1,h.2.2.2,D.small.trans P.εprep_range.1.2⟩

theorem strip_small : D.input.d.η.toReal ≤ P.seed.threshold := D.size_mem.2.2.1

theorem seed_small : D.input.d.η.toReal ≤ P.witness.base.εS :=
  D.size_mem.2.2.2.2.1.trans (SelectedGeometry.seed_threshold _ _)

/-- The size is at most `η₁ < δ_*`, so the selected joined pair is available. -/
theorem below_selection : D.input.d.η < ENNReal.ofReal A.δ_star := D.input.strict

/-- The formulas for the physical and the auxiliary pair. -/
theorem pairs (x : X) :
    D.g₀ x = D.joinedMetric ((4:ℝ) • x) ∧ D.k₀ x = (4:ℝ) • D.joinedSecond ((4:ℝ) • x) ∧
    D.auxMetric x = 1 + p.cut.χ ((4:ℝ) • x) • (D.g₀ x - 1) ∧
    D.auxSecond x = p.cut.χ ((4:ℝ) • x) • D.k₀ x -
      ((1/3 : ℝ) * ∑ i, ∑ j, (D.auxMetric x)⁻¹ i j * (p.cut.χ ((4:ℝ) • x) • D.k₀ x) i j) •
        D.auxMetric x :=
  Cap.fields D.input x

/-- The normalized-data theorem with the low data constant `C_data` fixed before the input. -/
theorem normalized :
    Annulus.Defects.Conclusion D.input P.seed.strip.Cdata P.seed.strip.T :=
  P.seed.strip.normalized D.input

/-- The physical pair is smooth on `ℝ³`, lies between `e/2` and `2e` and satisfies the three
constraints. The auxiliary pair is smooth, trace free and flat for `|x| ≥ 1`, and equals the
physical pair for `|x| ≤ 3/4`. -/
theorem fields :
    (ContDiff ℝ ∞ D.g₀ ∧ ContDiff ℝ ∞ D.k₀ ∧ ContDiff ℝ ∞ D.auxMetric ∧
      ContDiff ℝ ∞ D.auxSecond) ∧
    (Annulus.Defects.comparison D.g₀ ∧ Annulus.Defects.comparison D.auxMetric) ∧
    (∀ x, metricTrace D.g₀ D.k₀ x = 0 ∧
      Extension.Classical.divergence Extension.Radial.partial₁ D.g₀ D.k₀ x = 0 ∧
      Extension.Classical.scalarCurvature Extension.Radial.partial₁ D.g₀ x =
        Extension.Classical.normKsq D.g₀ D.k₀ x) ∧
    (∀ x, metricTrace D.auxMetric D.auxSecond x = 0) ∧
    (∀ x, ‖x‖ ≤ 3/4 → D.auxMetric x = D.g₀ x ∧ D.auxSecond x = D.k₀ x) ∧
    ∀ x, 1 ≤ ‖x‖ → D.auxMetric x = 1 ∧ D.auxSecond x = 0 :=
  have h := D.normalized
  ⟨h.smooth,h.elliptic,h.physical,h.trace_zero,h.core,h.outer⟩

/-- For positive size the auxiliary pair satisfies (A1) of `st:initial-cont:setting` at the
constant `C₀^strip`. -/
theorem prepared (hp : 0 < D.ε) :
    Continuity.Prepared P.seed.strip.Cp D.ε D.auxMetric D.auxSecond :=
  P.seed.prepared D.input D.strip_small hp

/-- Reversal keeps the size and both metrics and changes the sign of both second forms. -/
theorem reversed_pairs : D.reversed.ε = D.ε ∧ D.reversed.g₀ = D.g₀ ∧ D.reversed.k₀ = -D.k₀ ∧
    D.reversed.auxMetric = D.auxMetric ∧ D.reversed.auxSecond = -D.auxSecond := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := D.input.sign
  exact ⟨congrArg ENNReal.toReal D.input.d.eta_reversed,h₁,h₃,h₂,h₄⟩

/-! ### The size of the physical pair -/

/-- The sizes `‖g₀ - e‖_{H^{j+2}_{-1/2}} + ‖k₀‖_{H^{j+1}_{-3/2}}` of the physical pair with the
weight `1 + |x|`. The derivatives are weak and each multi-index is counted once. -/
def weightedSize (j : ℕ) : ℝ≥0∞ :=
  Elliptic.ReferenceChart.weighted (j+2) (-1/2) (fun x => D.g₀ x - 1) +
    Elliptic.ReferenceChart.weighted (j+1) (-3/2) D.k₀

/-- The size `d = ‖g₀ - e‖_{H²_{-1/2}} + ‖k₀‖_{H¹_{-3/2}}`. -/
def d : ℝ := (D.weightedSize 0).toReal

/-- The sizes are the buffer sizes of Lemma `st:q2-unit:datum-norms`. -/
theorem weightedSize_eq (j : ℕ) : D.weightedSize j = datumSize bufferSize D.g₀ D.k₀ j := by
  obtain ⟨hg,hk,-⟩ := D.fields.1
  exact (congrArg₂ (· + ·) (Extension.DatumNorms.sizes_eq (hg.sub contDiff_const) _ _).1
    (Extension.DatumNorms.sizes_eq hk _ _).1).symm

/-- The sizes of all orders are finite. -/
theorem weightedSize_finite (j : ℕ) : D.weightedSize j < ⊤ := by
  have h := D.input.physical
  rw [D.weightedSize_eq,show D.g₀ = _ from D.input.h_eq,show D.k₀ = _ from D.input.l_eq,
    buffer_matrices h.smooth.1 h.smooth.2]
  exact h.finite _

/-- The explicit sum over the multi-indices, with weak derivatives `D^α`. -/
theorem weightedSize_sum (j : ℕ) : D.weightedSize j =
    ∑ α : Weighted.JetIndex (j+2), eLpNorm (fun x => (1 + ‖x‖) ^
      ((Weighted.degree α.val : ℝ) - (-1/2) - 3/2) •
        Weighted.derivative ⊤ α.val (fun x => D.g₀ x - 1) x) 2 volume +
    ∑ α : Weighted.JetIndex (j+1), eLpNorm (fun x => (1 + ‖x‖) ^
      ((Weighted.degree α.val : ℝ) - (-3/2) - 3/2) •
        Weighted.derivative ⊤ α.val D.k₀ x) 2 volume :=
  congrArg₂ (· + ·) (Elliptic.ReferenceChart.weighted_eq _ _ _)
    (Elliptic.ReferenceChart.weighted_eq _ _ _)

theorem ofReal_d : ENNReal.ofReal D.d = D.weightedSize 0 :=
  ENNReal.ofReal_toReal (D.weightedSize_finite 0).ne

theorem d_nonneg : 0 ≤ D.d := ENNReal.toReal_nonneg

end PreparedInput
end Curvature.Terminal
