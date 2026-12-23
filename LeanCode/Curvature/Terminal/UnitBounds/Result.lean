import Curvature.LowReference.ExportGeometry.Result
import Curvature.LowReference.ExportTransfer.Record
import Curvature.LowReference.ExportTransfer.Result
import Curvature.LowReference.LabelTransport.Waves
import Curvature.Main.Preparation
import Curvature.Terminal.UnitBounds.Assembly

/-!
# The signed input and all terminal orders from one pair

Theorem `st:a21-terminal-packet:actual`. Fix a preparation and a numerical record. There are
`M ≥ 1`, `0 < η_h ≤ η_0` and the constants of `terminal:bounds`, which depend only on the record and
on the order. For every `0 < η ≤ η_h` there is a signed input on the whole domain at
`(c_h,C_ext,M)`, `c_h = c_u/√20`, `C_ext = max(1,C_ext⁰)`, with all the terminal estimates at these
constants. At each joined pair it consists of the exports of one pair of provisional products.

The multiplier is `M = 4(C_ph + C_ca + U_0)` and the threshold is the minimum of 1, `η_0`, `C_0 ρ`,
the threshold of the elliptic step and `δ_*/2`.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Terminal.UnitBounds

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold
attribute [local instance] Time.Domain.charts Time.Domain.manifold

open Initial.Annulus (Parameters)
open LowReference.ExportTransfer (CartanTransfer cartan_transfer record_member)
open LowReference.LabelTransport (transport_families)
open LowReference.Selected (SignedDatum)
open NormalRecord (NumericalRecord UnitPreparation)
open NormalRecord.PrefixParameters.Admissible (exported_geometry)
open Recovery.AtomData (EntryIndex)
open Registration (NormalizedInput)
open UnitSystem (cap_item ellipticThreshold ellipticThreshold_pos)

/-- One provisional product of a signed datum with `η ≤ C_0 ρ` and all its conclusions, for the
export with either sign. -/
theorem exists_memberData {c : Extension.Classical.Choices} {s : Extension.Classical.Setup c}
    {p : Parameters s} {P : UnitPreparation.{0} p} {R : NumericalRecord P} {ρ : ℝ} {U : ℕ → ℝ}
    (h : RecordBudgets R ρ U) {Cca : ℝ} (cartan : CartanTransfer.{0,0,0,0} (U 0) Cca)
    {Y : SignedDatum s R.signedNumbers} (hη : Y.η ≤ P.C₀ * ρ) (b : Bool) :
    Nonempty (MemberData R U Cca Y b) := by
  have hY : Y.Prepared P.common.cap.input := R.datum_prepared Y
  have hδ := (R.datum_tests Y).2.2.1
  obtain ⟨V,-,hV,D,hD⟩ := h.unit_product hη hY
  obtain ⟨E⟩ := hD.entries
  have hm := record_member R V hD.reference
  choose Q h₁ h₂ h₃ using fun (j : ℕ) (a : EntryIndex j) =>
    transport_families R.admissible hδ V hD.reference E b a
  exact ⟨{
    hY := hY
    V := V
    half := hV
    D := D
    budgets := hD
    member := hm
    E := E
    geometry := (exported_geometry (h := R.admissible) (hη := R.size.2.2) hδ V b).bounds
    cartan := cartan V.product b _ _ _ hm hD.low (size_le_radius Y)
      (Y.range.2.trans R.signedNumbers.range.2)
    classes := ⟨Q,h₁,h₂,h₃⟩ }⟩

/-- **Theorem** `st:a21-terminal-packet:actual`. The numbers M and `η_h` and the sequences `b`, `L`,
`C` are chosen after the numerical record and before the size η. -/
theorem terminal_packet.{m,n,f,l} (E : Main.ExtensionData) {p : Parameters E.setup}
    {P : UnitPreparation.{0} p} (R : NumericalRecord P) :
    ∃ M ηh : ℝ, ∃ b L C : ℕ → ℝ, 1 ≤ M ∧ ηh ∈ Ioc 0 R.η₀ ∧ ∀ η ∈ Ioc (0:ℝ) ηh,
      ∃ A : NormalizedInput.{0,0} E.setup (R.signedNumbers.cu / √20) E.Cext M η,
        (∃ B : Bounds.{0,0,m,n,f,l} A, B.b = b ∧ B.L = L ∧ B.C = C) ∧
          ∀ z, FromProducts R A z := by
  obtain ⟨ρ,U,h⟩ := exists_budgets R
  obtain ⟨Cca,hC,hT⟩ := cartan_transfer.{0,0,0,0} (U 0) (h.one_le 0)
  obtain ⟨b,L,hb,hL,hcap⟩ := cap_item.{0,0,m,n,f,l} E.setup
  have hU := h.one_le
  have hC₀ : 0 < P.C₀ := lt_of_lt_of_le (by norm_num) (le_max_left 16 P.common.low.Cprep)
  have hη₀ : 0 < R.η₀ := R.range.1
  refine ⟨4 * (R.parameters.Cph + Cca + U 0),min R.η₀ (min (P.C₀ * ρ)
    (min 1 (min ellipticThreshold (E.setup.δ_star / 2)))),b,L,terminalConstant U,
    one_le_multiplier hU hC le_rfl,⟨lt_min hη₀ (lt_min (mul_pos hC₀ h.range.1)
      (lt_min one_pos (lt_min ellipticThreshold_pos (half_pos E.setup.δ_star_range.1)))),
      min_le_left _ _⟩,fun η hη => ?_⟩
  have h₁ : η ∈ Ioc 0 R.signedNumbers.η₀ := ⟨hη.1,hη.2.trans (min_le_left _ _)⟩
  have h₂ : η ≤ P.C₀ * ρ := hη.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ : η ≤ min 1 (min ellipticThreshold (E.setup.δ_star / 2)) :=
    hη.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  let T (z : Domain E.setup (R.signedNumbers.cu / √20) η) (b : Bool) :
      MemberData R U Cca (signedDatum R.signedNumbers h₁ z b) b :=
    (exists_memberData h hT h₂ b).some
  let A := signedInput h₁ T hU hC le_rfl E.one_le E.low
  obtain ⟨hf,hc⟩ := hcap A (cap_factor R.signedNumbers).2 h₃
  exact ⟨A,⟨terminalBounds h₁ T hU hC le_rfl E.one_le E.low hb hL hf hc,rfl,rfl,rfl⟩,
    fun z => signedInput_products h₁ T hU hC le_rfl E.one_le E.low z⟩

/-- The signed input with the terminal estimates in the form used for the common preparation. -/
theorem terminal_input.{z,v,w} (E : Main.ExtensionData) {p : Parameters E.setup}
    {P : UnitPreparation.{0} p} (R : NumericalRecord P) :
    ∃ M ηh : ℝ, 1 ≤ M ∧ ηh ∈ Ioc 0 R.η₀ ∧ ∀ η ∈ Ioc (0:ℝ) ηh,
      ∃ A : NormalizedInput.{0,0} E.setup (R.signedNumbers.cu / √20) E.Cext M η,
        Nonempty (Bounds.{0,0,z,z,v,w} A) := by
  obtain ⟨M,ηh,b,L,C,hM,hh,h⟩ := terminal_packet.{z,z,v,w} E R
  exact ⟨M,ηh,hM,hh,fun η hη => let ⟨A,⟨B,_⟩,_⟩ := h η hη; ⟨A,⟨B⟩⟩⟩

end Curvature.Terminal.UnitBounds
