import Curvature.NormalRecord.Buffer
import Curvature.NormalRecord.Choices

/-!
# The normal record

Definition `st:fd180-1:normal-record`. A record at the size ε is a selected datum for the low
choices and the multipliers, with `η ≤ 1`, the initial metric error `K₀ε ≤ 1/4`,
`e^{2d_*} ≤ 4/3`, `m ≤ m₀` and both outputs of `st:a20-reference-unit:exterior`. The selected datum
contains the cutoff input with its sign, the smooth normalized maximal development with its normal
product and its adapted Coulomb frame, the collars, the signed phases and the reference bootstrap.
This module contains the sizes of the record. The other conditions of the text are proved in
`Geometry`, `Potential` and `Fields`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.NormalRecord

open Initial.Annulus (Parameters)
open Optical.Lapse (ReferenceBounds)
open Strategy (Sign)
open Strategy.Selected (Datum Numbers joined signed weight)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- **Definition** `st:fd180-1:normal-record`, field 1. The conditions (S2) and (S5) at the size ε
with the frame constant `C_I` are `datum.R.small`. The bounds of the tried quantities on all
positive prefixes are `datum.bootstrap`, where the tests of (B9) and (B10) enter only the definition
of the outputs. The collar cover is `datum.collars`, and `outputs` contains the two conclusions of
the exterior lemma at m. -/
structure Record {L : Low p} (μ : Multipliers L) (ε : ℝ) where
  scale : ε ∈ Ioc (0:ℝ) 1
  datum : Datum.{u} L.choices (μ.numbers scale)
  unit : (μ.numbers scale).η ≤ 1
  initial : datum.framed.initialError ≤ ENNReal.ofReal (L.K₀ * ε)
  quarter : L.K₀ * ε ≤ 1/4
  tolerance : Real.exp (2 * μ.d) ≤ 4/3
  threshold : (μ.numbers scale).m ≤ L.exterior.m₀
  outputs : ReferenceBounds L.exterior datum.normalData

/-- A selected datum gives a record when `K₀` is at least the constant of the extension theorem and
the numbers satisfy the stated smallness conditions. The conclusions of the exterior lemma follow
from the guarantee of the low choices. -/
def Record.ofDatum {L : Low p} {μ : Multipliers L} {ε : ℝ} (h : ε ∈ Ioc (0:ℝ) 1)
    (Y : Datum.{u} L.choices (μ.numbers h)) (h₁ : (μ.numbers h).η ≤ 1)
    (h₂ : Extension.Classical.Final.extensionConstant A.C_low ≤ L.K₀) (h₃ : L.K₀ * ε ≤ 1/4)
    (h₄ : Real.exp (2 * μ.d) ≤ 4/3) (h₅ : μ.d ≤ L.exterior.d₀)
    (h₆ : (μ.numbers h).m ≤ L.exterior.m₀) : Record μ ε where
  scale := h
  datum := Y
  unit := h₁
  initial := Y.reference_slab.initial_error.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₂ h.1.le))
  quarter := h₃
  tolerance := h₄
  threshold := h₆
  outputs := L.guarantee Y.reference_slab μ.d ⟨μ.range.1.le,h₅⟩ Y.shear h₆

namespace Record

variable {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)

/-- The numbers of the record. -/
abbrev q : Numbers := μ.numbers N.scale

/-- The final time of the slab. -/
abbrev S : ℝ := N.datum.S

/-- The Cartesian size `ε_in` of the cap input. -/
def capSize : ℝ := N.datum.D.d.η.toReal

/-- The original buffer norm `d_b` of the joined pair. -/
def buffer : ℝ := weight N.datum.D

theorem length : N.S ∈ Ioc (0:ℝ) 1 := N.datum.length

/-- The number `d_b` is the buffer size of `st:q2-unit:datum-norms`, and it is the weighted sum
`d_CE` of the selected datum. -/
theorem buffer_eq : 0 ≤ N.buffer ∧ ENNReal.ofReal N.buffer =
    Extension.DatumNorms.datumSize Extension.DatumNorms.bufferSize
      (Extension.Classical.matrixField (joined N.datum.D).g)
      (Extension.Classical.matrixField (joined N.datum.D).k) 0 ∧
    ENNReal.ofReal N.buffer = (joined N.datum.D).weightedSum :=
  ⟨Strategy.Selected.weight_nonneg _,
    (Strategy.Selected.weight_eq _).trans (referenceSize_buffer _),
    (Strategy.Selected.weight_eq _).trans (Strategy.NormalGraph.referenceSize_eq _)⟩

/-- The Cartesian size is the same for both signs, and it is at most `min(η₁,ε_g)` and less than
`δ_*`. -/
theorem capSize_le : 0 ≤ N.capSize ∧ N.capSize ≤ min p.η₁ L.choices.threshold ∧
    N.capSize < A.δ_star ∧ ∀ s : Sign, (signed N.datum.D s).d.η.toReal = N.capSize := by
  have h (s : Sign) : (signed N.datum.D s).d.η.toReal = N.capSize :=
    congrArg ENNReal.toReal (Strategy.Selected.signed_size N.datum.D s)
  obtain ⟨h₁,h₂,h₃⟩ := Strategy.Selected.size_range N.datum.D N.datum.s
  rw [h] at h₁
  exact ⟨ENNReal.toReal_nonneg,le_min h₁ ((h N.datum.s).symm.trans_le N.datum.threshold),
    h₁.trans_lt (h₂.trans_lt h₃),h⟩

/-- The sizes `C_prep d_b ≤ ε` and `ε_in ≤ 2d_b ≤ ε ≤ m ≤ η ≤ 1`, with `16m ≤ η`. -/
theorem sizes : L.Cprep * N.buffer ≤ ε ∧ N.capSize ≤ 2 * N.buffer ∧ 2 * N.buffer ≤ ε ∧
    ε ≤ N.q.m ∧ N.q.m ≤ N.q.η ∧ N.q.η ≤ 1 ∧ 16 * N.q.m ≤ N.q.η := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := N.datum.cap_size
  exact ⟨N.datum.weight_le,(N.capSize_le.2.2.2 N.datum.s).symm.trans_le h₁,h₂,h₃,h₄,N.unit,
    (μ.numbers_le N.scale).2.2.2⟩

/-- The frame constant times the cap size is at most ε when `2C_I ≤ C_prep`. -/
theorem frame_le (h : 2 * L.CI ≤ L.Cprep) : L.CI * N.capSize ≤ ε :=
  (congrArg (L.CI * ·) (N.capSize_le.2.2.2 N.datum.s)).symm.trans_le (N.datum.cap_buffer h)

/-- The conditions (S2) and (S5) of the reference slab at the size ε: asymptotic flatness, the
bounds of the initial curvature and second form, also with `C_data`, the volume radius, the Coulomb
condition and the canonical initial frame with the bound `C_I ε`. -/
theorem initial_data : Strategy.Small N.datum.R.S L.CI ε ∧ ∃ hc : ConnectedSpace
      (N.datum.R.S.Leaf N.datum.R.S.zero), let D := N.datum.R.S.datum N.datum.R.S.zero hc
    D.AsymptoticallyFlat ∧
    Reduction.SmallData.size D (Reduction.SmallData.R D) ≤ ENNReal.ofReal ε ∧
    Reduction.SmallData.size D (Reduction.SmallData.K D) +
      Reduction.SmallData.size D (Reduction.SmallData.nablaK D) ≤ ENNReal.ofReal ε ∧
    Reduction.SmallData.size D (Reduction.SmallData.R D) ≤ ENNReal.ofReal (L.Cdata * ε) ∧
    Reduction.SmallData.size D (Reduction.SmallData.K D) +
      Reduction.SmallData.size D (Reduction.SmallData.nablaK D) ≤ ENNReal.ofReal (L.Cdata * ε) ∧
    ENNReal.ofReal (1/2) ≤ volumeRadius D.metric 1 ∧ N.datum.R.S.setting.Coulomb ∧
    ∃ s ∈ Ioc 0 N.S, ∃ B b₁ b₂, N.datum.R.S.InitialFrame s B b₁ b₂ (L.CI * ε) := by
  have h : ENNReal.ofReal ε ≤ ENNReal.ofReal (L.Cdata * ε) :=
    ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left N.scale.1.le L.one_le_Cdata)
  have H := N.datum.R.small
  exact ⟨H,H.connected,H.data.af,H.data.riem,H.data.second,H.data.riem.trans h,
    H.data.second.trans h,H.data.volume,H.coulomb,H.initial⟩

/-- The seven tried quantities `{1,2,3,4,8^ref,11,F}` on every positive prefix. -/
theorem bootstrap {s : ℝ} (h₀ : 0 < s) (hs : s ≤ N.S) :
    ∀ j ∈ Strategy.ReferenceLabel.trial, N.datum.R.Φ h₀ hs j ≤
      ENNReal.ofReal (Strategy.ReferenceLabel.bound μ.M ε j) := N.datum.bootstrap s h₀ hs

end Record

end Curvature.NormalRecord
