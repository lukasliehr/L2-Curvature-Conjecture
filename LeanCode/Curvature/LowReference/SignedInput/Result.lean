import Curvature.LowReference.Choices.Numbers
import Curvature.LowReference.SignedDatum.Preparation
import Curvature.LowReference.SignedInput.Intrinsic

/-!
# Signed inputs and size tests

Lemma `st:fd180-6:input`. At the scales of `scale:unit` the signed input `(g_o,qk_o)` of a signed
datum satisfies the size condition of the common preparation, and all size tests hold: `d_ph ≤
d_buf`, `C_buf d_ph ≤ ε`, `C_prep d_b ≤ ε`, `0 < ε ≤ min(1,E)`, `0 < m ≤ L` and `max(η,β) ≤ Δ`. The
normalized cap is `(g_o(4x),4qk_o(4x))`. It is maximal vacuum initial data with `I/2 ≤ g(0) ≤ 2I`,
all its sizes `P_j` are finite, and on every selected product they equal `P_j(ℝ³,z♯)` for the
unsigned pair `z♯(x) = (g_o(4x),4k_o(4x))`. The second part states the lemma for a numerical record,
where the preparation is the fixed one and `Δ = δ_pre`.
-/

open Set Manifold
open scoped ENNReal Manifold
noncomputable section

namespace Curvature.NormalRecord

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Harmonic (X)
open Initial.Annulus (Parameters)
open LowReference.Selected (SelectedProduct SignedDatum SignedNumbers)
open LowReference.SignedInput (cap_size product_size sharpSize)
open Registration (Sharp.metric Sharp.second)
open Restart.GraphSlab (interval)
open Strategy.NormalGraph (SpaceData)

universe u v

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

namespace UnitScale.Admissible

variable {U : UnitScale p} (h : U.Admissible.{u}) {E η₀ : ℝ} (hE : U.Size E η₀)

/-- The numbers of `st:fd180-6:datum` at the scales of `scale:unit`. -/
def signedNumbers : SignedNumbers :=
  ⟨U.base.buffer,U.base.low.Cprep,U.base.choices.C₀,U.base.M,U.d,η₀,h.base.prep,
    U.base.choices.lower,h.base.one_le_M,h.distortion.1,
    ⟨hE.range.1,hE.range.2.trans ((U.ηloc_le E).1.trans (by norm_num))⟩⟩

variable (Y : SignedDatum A (h.signedNumbers hE))

/-- The size tests of a signed datum, with `2d_b ≤ min(ε_prep,d_buf)` from `d_b ≤ c_u η`. -/
theorem signed_tests : 2 * Y.db ≤ U.base.capBound ∧ (0 < Y.ε ∧ Y.ε ≤ 1 ∧ Y.ε ≤ E) ∧
    (0 < Y.m ∧ Y.m ≤ U.L) ∧ Y.η ≤ 1/128 ∧ max Y.η Y.β ≤ U.Δ := by
  obtain ⟨-,h₁,-,-,-,⟨h₂,h₃⟩,h₄,h₅⟩ := Y.scales
  have h₆ : Y.η = U.base.choices.C₀ * (U.base.M * Y.ε) := h₅
  obtain ⟨k₁,k₂,k₃,k₄,k₅⟩ := h.tests hE h₂ (h₆.symm.trans_le Y.range.2)
  refine ⟨k₅ Y.db (h₁.trans_eq (congrArg (U.base.cu * ·) h₆)),⟨h₂,h₃,k₁⟩,
    ⟨mul_pos (one_pos.trans_le h.base.one_le_M) h₂,k₂⟩,h₆.trans_le k₃,?_⟩
  rw [← h₆] at k₄
  exact (max_le_max le_rfl h₄.le).trans k₄

/-- The signed input satisfies the size condition of the common preparation. -/
theorem signed_prepared : Y.Prepared U.base.input :=
  Y.prepared_of_size ((h.signed_tests hE Y).1.trans (min_le_left _ _))

/-- **Lemma** `st:fd180-6:input`. The scales are those of `scale:unit` with the last choices `E` and
`η₀`, and Y is a signed datum at these numbers.

* The signed input is prepared, and the six size tests hold.
* The normalized cap is `(g_o(4x),4qk_o(4x))`. It is complete maximal vacuum initial data on `ℝ³`
  with `I/2 ≤ g(0) ≤ 2I`.
* All sizes `P_j` of the cap are finite. On every selected product the sizes of the initial leaf are
  finite and equal to `P_j(ℝ³,z♯)` for the unsigned pair `z♯(x) = (g_o(4x),4k_o(4x))`. -/
theorem signed_input : ∃ hY : Y.Prepared U.base.input,
    (Y.dph ≤ U.base.buffer.dbuf ∧ U.base.buffer.Cbuf * Y.dph ≤ Y.ε ∧
      U.base.low.Cprep * Y.db ≤ Y.ε ∧ (0 < Y.ε ∧ Y.ε ≤ min 1 E) ∧ (0 < Y.m ∧ Y.m ≤ U.L) ∧
      max Y.η Y.β ≤ U.Δ) ∧
    (((Y.prepared hY).metric = Sharp.metric Y.datum ∧
        (Y.prepared hY).second = Y.sign.val • Sharp.second Y.datum) ∧
      SpaceData (Y.prepared hY).metric (Y.prepared hY).second ∧
      ∀ x v : X, 1/2 * ‖v‖^2 ≤ (Y.prepared hY).metric x v v ∧
        (Y.prepared hY).metric x v v ≤ 2 * ‖v‖^2) ∧
    (∀ j, (Y.prepared hY).space.datum.P j < ⊤ ∧
      (Y.prepared hY).space.datum.P j = sharpSize Y.datum j) ∧
    ∀ {S : ℝ} (R : SelectedProduct.{v} U.base.buffer (Y.prepared hY) S) (j : ℕ),
      R.development.leafSize ⟨0,(interval R.positive).zero⟩ j < ⊤ ∧
      R.development.leafSize ⟨0,(interval R.positive).zero⟩ j = sharpSize Y.datum j := by
  have hY := h.signed_prepared hE Y
  obtain ⟨h₁,⟨h₂,h₃,h₄⟩,h₅,-,h₆⟩ := h.signed_tests hE Y
  obtain ⟨h₀,-,-,h₇,h₈,-⟩ := Y.scales
  have hC : U.base.low.Cprep * Y.db ≤ Y.ε := h₇.trans_eq h₈
  have hd := Y.cap_bounds.1
  have hb : (0:ℝ) ≤ U.base.buffer.Cbuf := zero_le_one.trans U.base.buffer.one_le
  refine ⟨hY,⟨hd.trans (h₁.trans (min_le_right _ _)),?_,hC,⟨h₂,le_min h₃ h₄⟩,h₅,h₆⟩,
    ⟨Y.forward_cap hY,(Y.prepared hY).space,fun x v => ?_⟩,cap_size Y hY,fun R j => ?_⟩
  · calc U.base.buffer.Cbuf * Y.dph ≤ U.base.buffer.Cbuf * (2 * Y.db) :=
          mul_le_mul_of_nonneg_left hd hb
      _ = 2 * U.base.buffer.Cbuf * Y.db := by ring
      _ ≤ U.base.low.Cprep * Y.db :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans h.base.prep) h₀
      _ ≤ Y.ε := hC
  · rw [one_div]
    exact (Y.prepared hY).comparable x v
  · have he := product_size Y hY R j
    obtain ⟨k₁,k₂⟩ := cap_size Y hY j
    exact ⟨(he.trans k₂.symm).trans_lt k₁,he⟩

end UnitScale.Admissible

/-! ### At a numerical record -/

namespace NumericalRecord

variable {P : UnitPreparation.{u} p} (R : NumericalRecord P)

/-- The numbers of a numerical record are the ones at its scales. -/
theorem signedNumbers_scale : R.signedNumbers = R.scaled.signedNumbers R.size.1 := rfl

variable (Y : SignedDatum A R.signedNumbers)

/-- The size tests at a numerical record, with `Δ = δ_pre` and `η ≤ η_err/2`. -/
theorem datum_tests : (0 < Y.ε ∧ Y.ε ≤ 1 ∧ Y.ε ≤ R.E) ∧ (0 < Y.m ∧ Y.m ≤ R.scale.L) ∧
    max Y.η Y.β ≤ R.parameters.δpre ∧ (0 < Y.η ∧ Y.η ≤ P.errors.ηerr/2) :=
  have H := R.scaled.signed_tests R.size.1 Y
  ⟨H.2.1,H.2.2.1,H.2.2.2.2,Y.range.1,Y.range.2.trans R.size.2.1⟩

/-- The signed input is prepared for the fixed preparation of the record. -/
theorem datum_prepared : Y.Prepared P.common.cap.input := R.scaled.signed_prepared R.size.1 Y

/-- **Lemma** `st:fd180-6:input` at a numerical record. All sizes of the initial leaf are finite and
equal to `P_j(ℝ³,z♯)` on every selected product of the signed datum. -/
theorem datum_sizes (hY : Y.Prepared P.common.cap.input) {S : ℝ}
    (V : SelectedProduct.{v} P.common.cap.buffer (Y.prepared hY) S) (j : ℕ) :
    V.development.leafSize ⟨0,(interval V.positive).zero⟩ j < ⊤ ∧
      V.development.leafSize ⟨0,(interval V.positive).zero⟩ j = sharpSize Y.datum j :=
  (R.scaled.signed_input R.size.1 Y).2.2.2.2 V j

end NumericalRecord
end Curvature.NormalRecord
