import Curvature.LowReference.ExportTransfer.Statement
import Curvature.LowReference.Forcing.LapseInput
import Curvature.LowReference.UnitBudgets.Datum

/-!
# The normal record of a provisional product as a normalized member

For `st:fd180-7:cartan`. In the coordinates `(t,x)` of its product chart a framed product has the
lapse, the leaf metrics and the frame of the chart. For the product of the data of
`st:fm180-5:jet-data` these are the given lapse, metric and frame. The normal record of a
provisional product of length one has the lapse, the metric and the frame of the selected product
in the original labels, and both potentials arise from the same independent lowered entries, with
the first slot raised. So the reference product of the record is the normalized member of the
selected product, and with it every datum of `st:fd179-1:prefix` with this reference product.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

/-! ### A framed product in its product coordinates -/

namespace Curvature.LowReference.ExportTransfer

open Bel (ChartPoint)
open Connection (Setting)
open Harmonic (X)
open Optical.Lapse (slab)
open Optical.Lapse.Labels (e_push push push_apply)
open Recovery (FramedProduct)
open Recovery.AtomData (labels)

section Coordinates

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ} (P : FramedProduct C 0 S Λ) {z : ChartPoint}

/-- The leaf of a time of the slab in the coordinates. -/
theorem point_slice (hz : z ∈ slab S) :
    (fun x : X => P.point (z.1,x)) = P.leaf ⟨z.1,hz.1⟩ :=
  funext fun x => P.point_leaf ⟨z.1,hz.1⟩ x

/-- The lapse in the coordinates is the coefficient of the chart. -/
theorem labels_lapse (hz : z ∈ slab S) : (labels P).n z = P.chart.n z :=
  (P.chart.lapse_eq (P.point z)).trans (congrArg P.chart.n (P.map_point hz.1 z.2))

/-- The leaf metric in the coordinates is the coefficient of the chart. -/
theorem labels_metric (hz : z ∈ slab S) : (labels P).g z = P.chart.h z := by
  have h := (P.coordinates (P.point z)).2.2 ⟨z.1,hz.1⟩
  rw [← point_slice P hz] at h
  exact congrFun h z.2

/-- The differential of the chart inverts the push of the coordinates. -/
theorem chart_differential (hz : z ∈ slab S) (u : ChartPoint) :
    P.chart.dι (P.point z) (push I g t P.point z u) = u := by
  have hs (y : X) : (z.1,y) ∈ Icc 0 S ×ˢ (univ : Set X) := ⟨hz.1,mem_univ y⟩
  have h₁ : P.chart.dι (P.point z)
      (mfderiv 𝓘(ℝ,X) I (fun x : X => P.point (z.1,x)) z.2 u.2) = ((0:ℝ),u.2) := by
    have h := P.chart.slice_deriv hs z.2 u.2
    have he : P.chart.slice hs = fun x : X => P.point (z.1,x) := (point_slice P hz).symm
    rw [he] at h
    exact h
  have h₂ := P.velocity_coordinates (P.point z)
  rw [push_apply,map_add,map_smul,h₂]
  refine (congrArg (u.1 • ((1:ℝ),(0:X)) + ·) h₁).trans ?_
  ext <;> simp

/-- The frame in the coordinates is the image of the frame of the setting. -/
theorem labels_frame (hz : z ∈ slab S) (μ : Fin 4) :
    (labels P).e μ z = P.chart.dι (P.point z) (C.e μ (P.point z)) := by
  have h : push I g t P.point z ((labels P).e μ z) = C.e μ (P.point z) :=
    e_push (P := P.normalProduct) (C := C) hz μ
  rw [← h,chart_differential P hz]

end Coordinates

end Curvature.LowReference.ExportTransfer

/-! ### The product of the collar data -/

namespace Curvature.LowReference.JetData

open Optical.Lapse (Framed)
open Optical.NormalizedPhase.Interval
open Recovery.AtomData (labels)
open Recovery.Budgets (hilbert_frame hilbert_inclusion_deriv)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S Λ : ℝ} (D : JetData S Λ)

/-- The framed product of the collar data has in its coordinates `(t,x)` the lapse, the metric and
the frame of the data. -/
theorem framedProduct_labels :
    Coulomb.TimeRecord.Prefix D.toFramed (labels D.framedProduct) where
  le := le_rfl
  n _ hz := ExportTransfer.labels_lapse D.framedProduct hz
  g _ hz := ExportTransfer.labels_metric D.framedProduct hz
  e μ z hz := by
    refine (ExportTransfer.labels_frame D.framedProduct hz μ).trans ?_
    refine (hilbert_inclusion_deriv (D.framedProduct.point z) _).trans ?_
    refine (congrArg _ (hilbert_frame D.maximal (D.framedProduct.point z) μ)).trans ?_
    refine (Framed.dι_e (hm := D.maximal) (D.framedProduct.point z) μ).trans ?_
    exact congrArg (D.e μ) (D.framedProduct.map_point hz.1 z.2)

end Curvature.LowReference.JetData

/-! ### The normal record -/

namespace Curvature.LowReference.ExportTransfer

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold
attribute [local instance] Time.Domain.charts Time.Domain.manifold

open Initial.Annulus (Parameters)
open LowReference.Selected (SignedDatum)
open NormalRecord (NumericalRecord UnitPreparation)
open Optical.Lapse (slab)
open Optical.NormalizedPhase.Interval
open Recovery.Budgets (PrefixDatum ReferenceProduct)

universe u v

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
  {P : UnitPreparation.{u} p} (R : NumericalRecord P) {Y : SignedDatum A R.signedNumbers}
  {hY : Y.Prepared P.common.cap.input} (V : Y.ProvisionalProduct.{u} hY 1)

/-- The reference product of the normal record of a provisional product of length one is the
normalized member of the selected product. -/
theorem normal_member :
    Member V.product (R.normal V).reference.framed (R.normal V).reference.entries := by
  obtain ⟨-,-,-,-,hB,hF,hp⟩ :=
    (R.admissible.normal_geometry (R.datum_tests Y).2.2.1 V).product
  have hq := (R.normal V).jetData.framedProduct_labels
  refine ⟨⟨le_rfl,fun z hz => (hq.n hz).trans (hp.n hz),fun z hz => (hq.g hz).trans (hp.g hz),
    fun μ z hz => (hq.e μ hz).trans (hp.e μ hz)⟩,fun z hz l => ?_⟩
  have hz' : incl ((R.normal V).reference.framed.point z) = z :=
    (R.normal V).reference.framed.map_point hz.1 z.2
  have h₁ : (R.normal V).reference.entries.B l ((R.normal V).reference.framed.point z) =
      Connection.lower ((R.normal V).potentialMatrix l z) :=
    congrArg (fun y => Connection.lower ((R.normal V).potentialMatrix l y)) hz'
  have h₂ (q : Strategy.Pair) : (R.normal V).B (l,q) ((R.normal V).product z) =
      V.product.B (l,q) (V.product.F z) :=
    (congrFun (congrFun hB (l,q)) _).trans (congrArg (V.product.B (l,q)) (hF z hz))
  refine h₁.trans (Matrix.ext fun α β => ?_)
  exact congrArg (fun U : Strategy.Pair → ℝ => Connection.sign α * Strategy.Slab.skew U α β)
    (funext h₂)

/-- A datum of `st:fd179-1:prefix` whose reference product is the one of the normal record of a
provisional product of length one is a normalized member of the selected product. The hypothesis is
the first field of `NumericalRecord.UnitBudgets`, whose field `low` contains the low estimates of
this member. These are the two hypotheses on the member in `CartanTransfer`. -/
theorem record_member {D : PrefixDatum.{v} R.prefixConstants 1}
    (hD : D.toReferenceProduct = (R.normal V).reference) :
    Member V.product D.framed D.entries := by
  have h (Q : ReferenceProduct 1) (hQ : Q = (R.normal V).reference) :
      Member V.product Q.framed Q.entries := by
    subst hQ
    exact normal_member R V
  exact h _ hD

end Curvature.LowReference.ExportTransfer
