import Curvature.LowReference.Choices.Scales
import Curvature.LowReference.SignedDatum.Preparation

/-!
# The unsigned input and the sizes of a signed datum

For `st:fd180-5:normal`, steps 1 and 3 of the proof. The unsigned pair `(g_o,k_o)` on `ℝ³` is an
input of the cutoff preparation. Its joined pair is `(g_o,k_o)` itself, with `d_CE = d_b`, and its
signed input is the input of the signed preparation. For the numbers of `st:fd180-5:choices` and
`max(η,β) ≤ δ_pre` the sizes satisfy
`2d_b ≤ C_prep d_b ≤ ε ≤ m ≤ η ≤ min(1/64,θ_cap)`, `m ≤ m₀`, `K₀m ≤ 1/4` and `C_buf d_ph ≤ ε`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.LowReference.Selected

open Atoms.NormalizedWeights (scaleH scaleK)
open Extension.Classical (ReferenceData Setup matrixField)
open Extension.Classical.Final (metricField)
open Harmonic (X)
open Initial.Annulus (CutoffInput Parameters)
open Optical.NormalData (plus)
open Strategy (Sign)
open Strategy.NormalGraph (referenceSize)
open Terminal (InputChoices PreparedInput)

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}

/-- The joined pair of the unsigned input is `(g_o,k_o)`. -/
theorem globalInput_fields_unique (Z : ReferenceData A)
    (w : Extension.Classical.Boundary.Fields c (globalInput Z).data A.s) :
    w.g = Z.g ∧ w.k = Z.k := by
  have he : signedInput Z plus = globalInput Z := if_pos rfl
  have h := signedInput_fields_unique Z plus
  rw [he] at h
  exact ⟨(h w).1,(h w).2.trans (one_smul ℝ Z.k)⟩

namespace SignedDatum

variable {q : SignedNumbers} (Y : SignedDatum A q) {P : InputChoices p} (hY : Y.Prepared P)

/-- The unsigned input `(g_o,k_o)` on `ℝ³` of a signed datum. -/
def unsigned : CutoffInput p :=
  (PreparedInput.ofInput (P := P) (globalInput Y.datum)
    ((globalInput_size Y.sign).symm.trans_le hY)).input

/-- The joined pair of the unsigned input is `(g_o,k_o)` itself. -/
theorem unsigned_fields : (Strategy.Selected.joined (Y.unsigned hY)).g = Y.datum.g ∧
    (Strategy.Selected.joined (Y.unsigned hY)).k = Y.datum.k :=
  globalInput_fields_unique Y.datum (Strategy.Selected.joined (Y.unsigned hY)).fields

/-- The unsigned input multiplied by the sign q is the input `(g_o,qk_o)` of the preparation. -/
theorem unsigned_signed :
    Strategy.Selected.signed (Y.unsigned hY) Y.sign = (Y.prepared hY).input := by
  symm
  rcases Strategy.Selected.signed_cases (Y.unsigned hY) Y.sign with ⟨hs,he⟩ | ⟨hs,he⟩
  · rw [he]
    have h₁ : signedInput Y.datum Y.sign = globalInput Y.datum := if_pos hs
    exact CutoffInput.mk.injEq _ _ _ _ |>.mpr h₁
  · rw [he]
    have h₁ : signedInput Y.datum Y.sign = (globalInput Y.datum).reversed :=
      if_neg (by rw [hs]; norm_num)
    exact CutoffInput.mk.injEq _ _ _ _ |>.mpr h₁

/-- `d_CE = d_b`, and the ball size of the unsigned input is `ε_in`. -/
theorem unsigned_size : referenceSize (Strategy.Selected.joined (Y.unsigned hY)) =
      ENNReal.ofReal Y.db ∧ Strategy.Selected.weight (Y.unsigned hY) = Y.db ∧
    (Y.unsigned hY).d.η.toReal = Y.εin := by
  obtain ⟨hg,hk⟩ := Y.unsigned_fields hY
  have h₁ : referenceSize (Strategy.Selected.joined (Y.unsigned hY)) = ENNReal.ofReal Y.db := by
    rw [NormalRecord.referenceSize_buffer,hg,hk,Y.ofReal_db]
  refine ⟨h₁,?_,congrArg ENNReal.toReal (globalInput_size Y.sign).symm⟩
  rw [Strategy.Selected.weight,h₁,ENNReal.toReal_ofReal Y.scales.1]

/-- The normalized initial pair of the preparation is the signed dilation of the joined pair of
the unsigned input. -/
theorem unsigned_dilation :
    (Y.prepared hY).metric = metricField (scaleH (Strategy.Selected.joined (Y.unsigned hY)).g) ∧
    (Y.prepared hY).second =
      metricField (scaleK Y.sign.val (Strategy.Selected.joined (Y.unsigned hY)).k) := by
  obtain ⟨hg,hk⟩ := Y.unsigned_fields hY
  obtain ⟨hg',hk'⟩ := signedInput_fields_unique Y.datum Y.sign (Y.prepared hY).input.w
  have h₁ : scaleK 1 (Y.sign.val • Y.datum.k) = scaleK Y.sign.val Y.datum.k := by
    funext x
    rw [scaleK,scaleK,Pi.smul_apply,smul_smul,mul_one]
  constructor
  · exact congrArg (fun G => metricField (scaleH G)) (hg'.trans hg.symm)
  · rw [hk,← h₁]
    exact congrArg (fun K => metricField (scaleK 1 K)) hk'

/-- `C_buf d_ph ≤ 2C_buf d_b ≤ C_prep d_b ≤ ε`. -/
theorem buffer_le : q.buffer.Cbuf * (Y.prepared hY).d ≤ Y.ε := by
  have h₁ : (Y.prepared hY).d ≤ 2 * Y.db := (Y.prepared_pair hY).2.2.1.trans_le Y.cap_bounds.1
  have hC : 0 ≤ q.buffer.Cbuf := zero_le_one.trans q.buffer.one_le
  calc q.buffer.Cbuf * (Y.prepared hY).d ≤ q.buffer.Cbuf * (2 * Y.db) :=
        mul_le_mul_of_nonneg_left h₁ hC
    _ = 2 * q.buffer.Cbuf * Y.db := by ring
    _ ≤ q.Cprep * Y.db := mul_le_mul_of_nonneg_right q.Cprep_le.2 Y.scales.1
    _ ≤ Y.ε := Y.scales.2.2.2.1.trans_eq Y.scales.2.2.2.2.1

end SignedDatum

end Curvature.LowReference.Selected

namespace Curvature.NormalRecord.PrefixParameters.Admissible

open Initial.Annulus (Parameters)
open LowReference.Selected (SignedDatum)
open Strategy.Selected (Numbers)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {V : PrefixParameters p} (h : V.Admissible.{u}) {η₀ : ℝ} {hη : η₀ ∈ Ioc (0:ℝ) 1}
    (Y : SignedDatum A (h.signedNumbers hη))

/-- The numbers of the selected datum at the size ε of the signed datum. -/
abbrev datumNumbers : Numbers := V.multipliers.numbers Y.scales.2.2.2.2.2.1

/-- They have the sizes ε, m, η and β of the signed datum. -/
theorem datumNumbers_eq : (h.datumNumbers Y).ε = Y.ε ∧ (h.datumNumbers Y).m = Y.m ∧
    (h.datumNumbers Y).η = Y.η ∧ (h.datumNumbers Y).β = Y.β :=
  ⟨rfl,rfl,Y.scales.2.2.2.2.2.2.2.symm,Y.scales.2.2.2.2.2.2.1.symm⟩

variable {Y} (hδ : max Y.η Y.β ≤ V.δpre)
include hδ

theorem datumNumbers_le : max (h.datumNumbers Y).η (h.datumNumbers Y).β ≤ V.δpre := by
  obtain ⟨-,-,h₁,h₂⟩ := h.datumNumbers_eq Y
  rwa [h₁,h₂]

/-- The sizes of step 1: `2d_b ≤ C_prep d_b ≤ ε ≤ m ≤ η ≤ min(1/64,θ_cap)`, `m ≤ m₀` and
`K₀m ≤ 1/4`. -/
theorem datum_sizes : (2 * Y.db ≤ V.low.Cprep * Y.db ∧ V.low.Cprep * Y.db ≤ Y.ε ∧ Y.ε ≤ Y.m ∧
      Y.m ≤ Y.η) ∧ Y.η ≤ min (1/64) V.ceilings.θcap ∧ Y.m ≤ V.common.m₀ ∧
    V.low.K₀ * Y.m ≤ 1/4 := by
  obtain ⟨-,-,h₁,-⟩ := h.datumNumbers_eq Y
  obtain ⟨k₁,k₂,k₃,-,k₅,-⟩ := h.tests Y.scales.2.2.2.2.2.1 rfl (h.datumNumbers_le hδ)
  have h₂ : (h.datumNumbers Y).η ≤ 1/64 :=
    ((le_max_left _ _).trans k₃).trans h.ceilings.optical_le.1
  rw [h₁] at h₂ k₅
  refine ⟨⟨Y.scales.2.2.1,Y.scales.2.2.2.1.trans_eq Y.scales.2.2.2.2.1,
    (h.datumNumbers Y).ε_le_m,?_⟩,le_min h₂ k₅,k₁,k₂⟩
  exact h₁ ▸ (h.datumNumbers Y).m_le_η

/-- `2d_b ≤ ε ≤ m ≤ η ≤ θ_cap`. -/
theorem datum_cap : 2 * Y.db ≤ V.ceilings.θcap := by
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅,-⟩ := h.datum_sizes hδ
  exact (((h₁.trans h₂).trans h₃).trans h₄).trans (h₅.trans (min_le_right _ _))

/-- The size condition of the common preparation holds. -/
theorem datum_prepared : Y.Prepared V.common.cap.input :=
  Y.prepared_of_size ((h.datum_cap hδ).trans h.ceilings.cap_le.1)

/-- `d_ph ≤ ε ≤ d_buf`. -/
theorem datum_buffer : Y.dph ≤ Y.ε ∧ Y.ε ≤ V.common.cap.buffer.dbuf := by
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅,-⟩ := h.datum_sizes hδ
  exact ⟨Y.cap_bounds.1.trans (h₁.trans h₂),
    (h₃.trans h₄).trans (h₅.trans ((min_le_right _ _).trans h.ceilings.cap_le.2.1))⟩

/-- The ball size is in the range of the graph and of the selected inverse. -/
theorem datum_threshold : Y.εin ≤ p.η₁ ∧
    Y.εin ≤ min V.low.choices.inverse.ε V.low.choices.threshold := by
  have h₁ := Y.ball_size.2.2.trans (h.datum_cap hδ)
  have h₂ := h.ceilings.cap_range h.common
  exact ⟨h₁.trans h₂.1,h₁.trans h₂.2⟩

end Curvature.NormalRecord.PrefixParameters.Admissible
