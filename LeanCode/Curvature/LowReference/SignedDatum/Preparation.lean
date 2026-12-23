import Curvature.LowReference.CapSizes
import Curvature.LowReference.SignedDatum.Input
import Curvature.Strategy.Selected.Signed

/-!
# Signed preparation from the global joined pair

Lemma `st:x3-180:signed-preparation`. A joined pair `(g,k)` of the extension theorem with
`2d_b ≤ ε_prep` is, for each sign q, the input `(g,qk)` on `ℝ³` of the common preparation, and its
joined pair is `(g,qk)` again. All sizes `M_{j,b}` are finite by the tame estimate. The ball size is
the size `δ` of the original input for both signs, so the pointwise estimate of the extension
theorem bounds `g(4x) - I` by `C_ext a`. The seeds of both signs use the same strip witnesses,
profiles and cutoffs.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.LowReference.Selected

open Angular (Sphere)
open CapSizes (cap_sizes scaledMetric scaledSecond)
open Extension.Classical (ReferenceData Setup eSym matrixField symEntries)
open Extension.Classical.Final (extensionConstant extensionConstant_ge)
open Extension.DatumNorms (bufferSize datumSize)
open Harmonic (X)
open Initial (Continuity.Prepared Physical.count)
open Initial.Annulus (CutoffInput Parameters)
open Initial.StripSelection (Frame)
open Optical.NormalData (minus plus)
open Strategy (Sign)
open Terminal (InputChoices PreparedInput buffer_matrices)

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A} (Z : ReferenceData A)

/-- The buffer sizes `M_{j,b}` of the joined pair, with `d_b = M_{0,b}`. -/
def joinedSize (j : ℕ) : ℝ≥0∞ := datumSize bufferSize (matrixField Z.g) (matrixField Z.k) j

/-- The entries of the joined pair are smooth. -/
theorem joined_entries : ContDiff ℝ ∞ (matrixField Z.g) ∧ ContDiff ℝ ∞ (matrixField Z.k) :=
  ⟨symEntries.toContinuousLinearMap.contDiff.comp Z.fields.g_smooth,
    symEntries.toContinuousLinearMap.contDiff.comp Z.fields.k_smooth⟩

/-- `M_{j,b} ≤ √N_{j+2} C^tame_{j+2} D_j < ∞`, with the norms `D_j` of the original input on the
ball. -/
theorem joinedSize_tame (j : ℕ) : joinedSize Z j ≤ ENNReal.ofReal (Physical.count (j+2)) *
    (ENNReal.ofReal (A.Ctame (j+2)) * Z.input.D j) ∧ joinedSize Z j < ⊤ := by
  have h₁ : joinedSize Z j ≤ ENNReal.ofReal (Physical.count (j+2)) *
      (ENNReal.ofReal (A.Ctame (j+2)) * Z.input.D j) := by
    refine (buffer_matrices Z.fields.g_smooth Z.fields.k_smooth j).trans_le
      ((Initial.Physical.sum_compare (j+2) Z.g Z.k).trans (mul_le_mul_right ?_ _))
    exact Z.conclusion.2.2.1 (j+2) (by omega)
  exact ⟨h₁,h₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Z.input.D_finite j)))⟩

/-- The ball size of the signed input is at most `2d_b`. -/
theorem signedInput_joined (s : Sign) : (signedInput Z s).η ≤ 2 * joinedSize Z 0 := by
  rw [(signedInput_size Z s).1,joinedSize,← NormalRecord.referenceSize_buffer,
    Strategy.NormalGraph.referenceSize_eq]
  exact Z.input_le

variable {Z} {P : InputChoices p}

/-- If `2d_b ≤ ε_prep`, the input `(g,qk)` on `ℝ³` satisfies the size condition of the
preparation. -/
theorem signedInput_prepared (h : 2 * joinedSize Z 0 ≤ ENNReal.ofReal P.εprep) (s : Sign) :
    (signedInput Z s).η ≤ ENNReal.ofReal P.εprep := (signedInput_joined Z s).trans h

/-- The size of the unsigned input `(g,k)` on `ℝ³` is the one of every signed input. -/
theorem globalInput_size (s : Sign) : (signedInput Z s).η = (globalInput Z).η := by
  rcases s.property with h | h
  · have he : signedInput Z s = (globalInput Z).reversed := if_neg (by rw [h]; norm_num)
    rw [he,(globalInput Z).eta_reversed]
  · have he : signedInput Z s = globalInput Z := if_pos h
    rw [he]

theorem globalInput_prepared (h : 2 * joinedSize Z 0 ≤ ENNReal.ofReal P.εprep) :
    (globalInput Z).η ≤ ENNReal.ofReal P.εprep :=
  (globalInput_size plus).symm.trans_le (signedInput_prepared h plus)

/-- The unsigned pair `(g,k)` on `ℝ³` as an input of the preparation. -/
def globalPrepared (h : 2 * joinedSize Z 0 ≤ ENNReal.ofReal P.εprep) : PreparedInput P :=
  .ofInput (globalInput Z) (globalInput_prepared h)

/-- The signed pair `(g,qk)` on `ℝ³` as an input of the preparation. -/
def signedPrepared (h : 2 * joinedSize Z 0 ≤ ENNReal.ofReal P.εprep) (s : Sign) :
    PreparedInput P := .ofInput (signedInput Z s) (signedInput_prepared h s)

/-- The signed input is the unsigned one with the sign of `st:fd152-4:selected`. In particular the
annulus witnesses, the operators and the strip witnesses are the same for both signs. -/
theorem signedPrepared_input (h : 2 * joinedSize Z 0 ≤ ENNReal.ofReal P.εprep) (s : Sign) :
    (signedPrepared h s).input = Strategy.Selected.signed (globalPrepared h).input s := by
  rcases Strategy.Selected.signed_cases (globalPrepared h).input s with ⟨hs,he⟩ | ⟨hs,he⟩
  · rw [he]
    have h₁ : signedInput Z s = globalInput Z := if_pos hs
    exact CutoffInput.mk.injEq _ _ _ _ |>.mpr h₁
  · rw [he]
    have h₁ : signedInput Z s = (globalInput Z).reversed := if_neg (by rw [hs]; norm_num)
    exact CutoffInput.mk.injEq _ _ _ _ |>.mpr h₁

/-- **Lemma** `st:x3-180:signed-preparation`. Let `(g,k)` be a joined pair of the extension theorem
with `2d_b ≤ ε_prep`. All `M_{j,b}` are finite. For each sign q the pair `(g,qk)` on `ℝ³` is an
input of the preparation and its joined pair is `(g,qk)`. The normalized pair is
`(g(4x),4qk(4x))`, with low weighted size at most `2d_b` and finite sizes of all orders. The ball
size a does not depend on the sign, `a ≤ 2d_b`, and `|g(4x) - I|_op ≤ C_ext a`. For both signs the
seed is the one of `st:fm096-2:cap-seed` for the witnesses and profiles of P, with `p_- = U` and
`p_+(x,ω) = -U(x,-ω)`, and it is affine at size zero. -/
theorem signed_preparation (h : 2 * joinedSize Z 0 ≤ ENNReal.ofReal P.εprep) :
    (∀ j, joinedSize Z j < ⊤) ∧ ∀ s : Sign,
      let D : PreparedInput P := signedPrepared h s
      (D.input.d.domain = ⊤ ∧ D.input.d.g = Z.g ∧ D.input.d.k = s.val • Z.k) ∧
      (D.joinedMetric = matrixField Z.g ∧ D.joinedSecond = s.val • matrixField Z.k) ∧
      (D.g₀ = scaledMetric (matrixField Z.g) ∧ D.k₀ = scaledSecond s.val (matrixField Z.k)) ∧
      (D.weightedSize 0 ≤ 2 * joinedSize Z 0 ∧ ∀ j : ℕ, D.weightedSize j ≤
        ENNReal.ofReal (4 ^ ((j:ℝ) + 1/2)) * joinedSize Z j ∧ D.weightedSize j < ⊤) ∧
      (D.ε = Z.input.δ.toReal ∧ ENNReal.ofReal D.ε ≤ 2 * joinedSize Z 0 ∧
        ∀ x, ‖euclideanOperator (D.g₀ x - 1)‖ ≤ extensionConstant A.C_low * D.ε) ∧
      (∀ B : Frame, D.U = P.seed.U D.input D.strip_small B) ∧
      (0 < D.ε → Continuity.Prepared P.seed.strip.Cp D.ε D.auxMetric D.auxSecond) ∧
      (D.ε = 0 → ∀ (x : X) (w : Sphere), D.U (x,w) = ⟪x,w.val⟫) ∧
      ∀ (x : X) (w : Sphere), D.phase minus (x,w) = D.U (x,w) ∧
        D.phase plus (x,w) = -D.U (x,-w) := by
  refine ⟨fun j => (joinedSize_tame Z j).2,fun s => ?_⟩
  intro D
  obtain ⟨hg,hk⟩ := signedInput_fields_unique Z s D.input.w
  have h₁ : D.joinedMetric = matrixField Z.g := congrArg matrixField hg
  have h₂ : D.joinedSecond = s.val • matrixField Z.k :=
    (congrArg matrixField hk).trans (funext fun _ => rfl)
  have h₃ : D.g₀ = scaledMetric (matrixField Z.g) := funext fun x =>
    (D.pairs x).1.trans (congrFun h₁ _)
  have h₄ : D.k₀ = scaledSecond s.val (matrixField Z.k) := funext fun x => by
    rw [(D.pairs x).2.1,h₂,scaledSecond,Pi.smul_apply,mul_smul]
  obtain ⟨he₁,he₂⟩ := joined_entries Z
  have hc := cap_sizes he₁ he₂ s.property
  have h₅ (j : ℕ) : D.weightedSize j =
      datumSize bufferSize (scaledMetric (matrixField Z.g)) (scaledSecond s.val (matrixField Z.k))
        j := by rw [D.weightedSize_eq,h₃,h₄]
  have h₆ : D.ε = Z.input.δ.toReal := congrArg ENNReal.toReal (signedInput_size Z s).1
  refine ⟨signedInput_fields Z s,⟨h₁,h₂⟩,⟨h₃,h₄⟩,⟨(h₅ 0).trans_le hc.1,fun j =>
    ⟨(h₅ j).trans_le (hc.2.1 j),D.weightedSize_finite j⟩⟩,⟨h₆,?_,fun x => ?_⟩,D.U_basis,D.prepared,
    fun h₀ => (D.U_zero h₀).1,fun x w => ⟨D.phase_minus x w,D.phase_plus x w⟩⟩
  · rw [D.size_eq.1]
    exact signedInput_joined Z s
  · have hC : 0 ≤ extensionConstant A.C_low := zero_le_two.trans (extensionConstant_ge A.C_low_ge)
    have h₇ : D.g₀ x - 1 = symEntries (Z.g ((4:ℝ) • x) - eSym) := by
      rw [map_sub,h₃]
      exact congrArg (matrixField Z.g ((4:ℝ) • x) - ·) Extension.Classical.entries_e.symm
    rw [h₇,h₆]
    refine (opNorm_le_frobenius _).trans ?_
    rw [symEntries.norm_map]
    refine le_trans ?_ (Z.conclusion.2.1.2 ((4:ℝ) • x))
    refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow ?_ (by norm_num))
    exact le_add_of_nonneg_right (norm_nonneg _)

namespace SignedDatum

variable {q : SignedNumbers} (Y : SignedDatum A q)

/-- The bound `2d_b ≤ ε_prep` gives the size condition of the preparation for the signed input of a
signed datum. -/
theorem prepared_of_size (h : 2 * Y.db ≤ P.εprep) : Y.Prepared P := by
  refine signedInput_prepared (Z := Y.datum) ?_ Y.sign
  rw [joinedSize,← Y.ofReal_db,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.ofReal_le_ofReal h

/-- The buffer sizes of a signed datum: `d_ph ≤ 2d_b`, `a ≤ 2d_b`, and the sizes of all orders of
the unsigned pair and of the normalized cap are finite. -/
theorem cap_bounds : Y.dph ≤ 2 * Y.db ∧ Y.εin ≤ 2 * Y.db ∧
    (∀ j, joinedSize Y.datum j < ⊤) ∧
    (∀ j, datumSize bufferSize Y.capMetric Y.capSecond j < ⊤) ∧
    ∀ x, ‖euclideanOperator (Y.capMetric x - 1)‖ ≤ extensionConstant A.C_low * Y.εin := by
  obtain ⟨he₁,he₂⟩ := joined_entries Y.datum
  obtain ⟨h₁,h₂,-⟩ := cap_sizes he₁ he₂ Y.sign.property
  have hf := fun j => (joinedSize_tame Y.datum j).2
  refine ⟨?_,Y.ball_size.2.2,hf,fun j => (h₂ j).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hf j)),fun x => ?_⟩
  · refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg zero_le_two Y.scales.1) ?_
    rw [ENNReal.ofReal_mul zero_le_two,Y.ofReal_db,ENNReal.ofReal_ofNat]
    exact h₁
  · have hC : 0 ≤ extensionConstant A.C_low := zero_le_two.trans (extensionConstant_ge A.C_low_ge)
    have h₇ : Y.capMetric x - 1 = symEntries (Y.datum.g ((4:ℝ) • x) - eSym) := by
      rw [map_sub]
      exact congrArg (matrixField Y.datum.g ((4:ℝ) • x) - ·) Extension.Classical.entries_e.symm
    rw [h₇,εin,(signedInput_size Y.datum Y.sign).1]
    refine (opNorm_le_frobenius _).trans ?_
    rw [symEntries.norm_map]
    refine le_trans ?_ (Y.datum.conclusion.2.1.2 ((4:ℝ) • x))
    refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow ?_ (by norm_num))
    exact le_add_of_nonneg_right (norm_nonneg _)

end SignedDatum

end Curvature.LowReference.Selected
