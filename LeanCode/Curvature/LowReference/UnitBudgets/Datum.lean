import Curvature.LowReference.NormalLabels.Waves
import Curvature.LowReference.SignedInput.Result
import Curvature.LowReference.UnitBudgets.FixedPhases
import Curvature.LowReference.UnitBudgets.LeafSizes

/-!
# The prepared prefix of a provisional product

For `st:fd180-6:budgets`, item 2 of the proof. A numerical record determines the parameters of
`st:fd179-1:prefix`: `M`, `K_ℓ`, `R_* = R_b`, the Hessian family with its tolerances, `C_g` and
`C_wave`. Every provisional product of a signed datum at the numbers of the record carries

* the low prefix of `st:fd180-2:prefix` on its normal record, with the wave record of
  `st:fd180-5:labels` and `‖𝐑(0)‖₂ ≤ ε`,
* the error record of `st:zp-s147:errors` at `(K_R,η)`,
* the bounds of `st:fd180-2:uniform`, hence `Φ_j(S) ≤ b_j/2` on `J_ref` and `D(S) ≤ d_*/2`,
* for each short datum of these bounds a datum of `st:fd179-1:prefix` of the size `m = Mε`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.NormalRecord

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold
attribute [local instance] Time.Domain.charts Time.Domain.manifold

open Aggregation.AssembledError (ErrorRecord)
open Initial.Annulus (Parameters)
open LowReference.CapCore (recordProduct)
open LowReference.Selected (SignedDatum referenceValue referenceValue_eq)
open Recovery.Budgets (PrefixConstants PrefixDatum ReferenceProduct ShortDatum)
open Strategy (ReferenceLabel)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The initial (B1) term of the sum of the normal lemma. It gives `‖𝐑(0)‖₂ ≤ ε` in the labels. -/
theorem PrefixParameters.Admissible.normal_curvature {V : PrefixParameters p}
    (h : V.Admissible.{u}) {η₀ : ℝ} {hη : η₀ ∈ Ioc (0:ℝ) 1}
    {Y : SignedDatum A (h.signedNumbers hη)} (hδ : max Y.η Y.β ≤ V.δpre)
    {hY : Y.Prepared V.common.cap.input} {S : ℝ} (R : Y.ProvisionalProduct.{u} hY S) :
    (h.normalRecord hδ R).datum.framed.leafSize 0 2 (h.normalRecord hδ R).datum.framed.R ≤
      ENNReal.ofReal Y.ε := by
  have h₁ := R.product.slab.framed_leafSize R.product.label (U := R.product.slab.R)
    (fun a z hz => R.product.slab.framed_R R.product.label hz a) 2 R.product.slab.zero
  exact (h₁.trans_le (le_self_add.trans le_self_add)).trans (h.normal_geometry hδ R).initial_sum

namespace NumericalRecord

variable {P : UnitPreparation.{u} p} (R : NumericalRecord P)

/-- The parameters of `st:fd179-1:prefix` of a numerical record. They precede the size, the datum
and its sign. -/
def prefixConstants : PrefixConstants where
  M := R.M
  Kl := R.budget.elliptic.K
  Cg := R.Cg
  Cwave := R.endpoint.Cwave
  R := P.common.low.radius
  family := R.budget.family
  γ := R.budget.γ
  β := R.budget.β
  one_le_M := (P.le_M R.endpoint).2.2
  one_le_Kl := R.budget.elliptic.one_le_K
  one_le_Cg := R.improved.one_le
  one_le_Cwave := R.witnesses.one_le_wave
  dyadic := ⟨P.common.low.exterior.jb,rfl⟩
  tolerances := R.scaled.budget.tolerances

variable {Y : SignedDatum A R.signedNumbers} {hY : Y.Prepared P.common.cap.input} {S : ℝ}
    (V : Y.ProvisionalProduct.{u} hY S)

/-- The normal record of a provisional product, with the original parameters. -/
def normal : Record.{u} R.multipliers Y.ε :=
  R.admissible.normalRecord (R.datum_tests Y).2.2.1 V

theorem normal_test : max (R.normal V).q.η (R.normal V).q.β ≤ R.parameters.δpre :=
  R.admissible.datumNumbers_le (R.datum_tests Y).2.2.1

theorem normal_sizes : (R.normal V).q.m = Y.m ∧ (R.normal V).q.η = Y.η ∧
    (R.normal V).q.β = Y.β :=
  (R.admissible.normal_geometry (R.datum_tests Y).2.2.1 V).sizes.2.2

/-- The four fields of `st:fd180-2:prefix` on the provisional product. -/
def lowPrefix : Prefix.{u} P.choices R.M R.d Y.ε where
  one_le := (P.le_M R.endpoint).2.2
  range := R.multipliers.range
  record := R.normal V
  optical := R.admissible.wave_record (R.normal V) (R.normal_test V)
  initial := R.admissible.normal_curvature (R.datum_tests Y).2.2.1 V

/-- The error record of `st:zp-s147:errors` at `(K_R,η)`. The size `β` is not compared with
`η_err`. -/
theorem normal_error : ErrorRecord (recordProduct (R.normal V)) P.errors.K (R.normal V).q.η := by
  have h : Y.η ≤ P.errors.ηerr := by
    linarith [(R.datum_tests Y).2.2.2.2,P.tolerances.ηerr_mem.1]
  exact R.admissible.error_record P.tolerances le_rfl (R.normal V) (R.normal_test V)
    ((R.normal_sizes V).2.1.trans_le h)

/-- The conclusions of `st:fd180-2:uniform` on the provisional product. -/
theorem improved_bounds : (R.lowPrefix V).UniformBounds P.errors.K R.endpoint.CL R.endpoint.Cfin
    R.endpoint.Cwave R.Cg :=
  R.improved.conclusions (R.lowPrefix V) R.distortion
    ((R.datum_tests Y).1.2.2.trans R.E_le.2.2.1) (R.normal_error V)

/-- `Φ_j(S) ≤ b_j/2` for `j ∈ J_ref` and `D(S) ≤ d_*/2`, from `M ≥ 2C_fin` and
`ε ≤ d_*/(2C_fin)`. -/
theorem half_bounds : (∀ j ∈ ReferenceLabel.all,
    referenceValue V.product.spacePhases V.product.positive le_rfl j ≤
      ENNReal.ofReal (ReferenceLabel.bound R.M Y.ε j / 2)) ∧
    V.product.distortion S ≤ ENNReal.ofReal (R.d / 2) := by
  have H := R.improved_bounds V
  obtain ⟨-,h₂,h₃⟩ := P.le_M R.endpoint
  have hM : 0 < R.M := one_pos.trans_le h₃
  have hC : 0 < R.endpoint.Cfin := one_pos.trans_le R.witnesses.one_le_fin
  constructor
  · intro j hj
    have h₀ := ReferenceLabel.bound_pos hM (R.datum_tests Y).1.1 j
    have he := referenceValue_eq (R.normal V).datum.R (R.normal V).length.1 le_rfl j
    refine he.trans_le ((H.quantities j hj).trans (ENNReal.ofReal_le_ofReal ?_))
    have h₄ : R.endpoint.Cfin / R.M ≤ 1/2 := by
      rw [div_le_div_iff₀ hM two_pos]
      linarith
    calc R.endpoint.Cfin / R.M * ReferenceLabel.bound R.M Y.ε j ≤
          1/2 * ReferenceLabel.bound R.M Y.ε j := mul_le_mul_of_nonneg_right h₄ h₀.le
      _ = ReferenceLabel.bound R.M Y.ε j / 2 := by ring
  · have hS : S ∈ Icc 0 S := ⟨V.product.positive.le,le_rfl⟩
    have he := R.admissible.normal_distortion (R.datum_tests Y).2.2.1 V hS
    refine he.symm.trans_le (H.distortion.trans (ENNReal.ofReal_le_ofReal ?_))
    have h₄ := (R.datum_tests Y).1.2.2.trans R.E_le.2.2.2
    rw [le_div_iff₀ (mul_pos two_pos hC)] at h₄
    linarith

/-- The chart fields of `st:fm179-2:slice-data` on the original product, at `R_* = R_b`. -/
theorem slice_data : (R.normal V).jetData.SliceData P.common.low.radius R.budget.elliptic.K
    R.budget.family R.budget.γ R.budget.β where
  toSliceTolerances := R.scaled.budget.tolerances
  charts := by
    intro t ht
    have G := R.scaled.budget.elliptic
    have H := G.bounds (R.normal V) R.scaled.d_le.2.2.1
      ((R.normal_sizes V).1.trans_le ((R.datum_tests Y).2.1.2.trans R.scaled.L_mem.2.2.2))
    have hc := H.charts ht
    rw [G.radius,G.first,G.second] at hc
    exact hc

/-- The datum of `st:fd179-1:prefix` of the size `m = Mε` with a short datum of the product. -/
def prefixDatum (D : ShortDatum.{0} (R.normal V).reference.wave R.endpoint.Cwave) :
    PrefixDatum.{0} R.prefixConstants S where
  toReferenceProduct := (R.normal V).reference
  ε := Y.ε
  pos := (R.datum_tests Y).1.1
  le_one := (R.datum_tests Y).1.2.1
  size_le := (R.datum_tests Y).2.1.2.trans R.scaled.L_mem.1.2
  product := (R.improved_bounds V).product
  estimates := (R.improved_bounds V).estimates
  slices := R.slice_data V
  fixed := ReferenceProduct.fixed_phases _ (R.improved_bounds V).fixed
  short := D

end NumericalRecord
end Curvature.NormalRecord
