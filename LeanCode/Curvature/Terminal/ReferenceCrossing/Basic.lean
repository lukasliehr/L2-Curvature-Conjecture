import Curvature.LowReference.Development.Agreement
import Curvature.Strategy.Bootstrap.Assumptions
import Curvature.Strategy.NormalGraph.LabelFields
import Curvature.Terminal.RestartFamily.Witness

/-!
# The conditions on the old reference products

For `st:a20-reference-supplier:crossing`. A selected product on `[0,d]` is crossable with the
constants `Λ, K, C_Φ, H, B_j, m` if on `[0,d)` the second form has length at most H, the intrinsic
sizes of the full leaves are at most `B_j`, the metric is Λ-comparable with the Euclidean metric in
the labels, the Ricci norm is at most K, the phase charts have the comparison `C_Φ`, and on every
positive compact prefix the connection bounds hold with m. The last condition is (B3) with the first
two terms of (B4), so it follows from (B3) and (B4) of `st:strategyoftheproof:bootstrap`.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 1024

namespace Curvature.Terminal.ReferenceCrossing

open Initial.Annulus (Parameters)
open LowReference.Selected (BufferNumbers SelectedProduct)
open RestartFamily (Witness)
open Restart.GraphSlab (interval lengthSup)
open Strategy.Label

universe u

variable {c₀ : Extension.Classical.Choices} {A : Extension.Classical.Setup c₀} {q : Parameters A}
    {P : InputChoices q} {N : BufferNumbers} {D : PreparedInput P} {d : ℝ}

/-- The conditions of `st:a20-reference-supplier:crossing` on one selected product on `[0,d]`. They
concern the times `0 ≤ t < d` only. The supremum of the length of k is bounded exactly when the
length is bounded at every point, see `RestartFamily.lengthSup_le_iff`. -/
structure Crossable (R : SelectedProduct.{u} N D d) (Λ K Cφ H m : ℝ) (B : ℕ → ℝ) : Prop where
  /-- `|k|_{g(t)} ≤ H`. -/
  second : ∀ s : interval R.positive, s.val < d →
    lengthSup (R.development.datum s) ≤ ENNReal.ofReal H
  /-- `P_j(Σ_t) ≤ B_j` for all `j ≥ 0`. -/
  sizes : ∀ s : interval R.positive, s.val < d → ∀ j,
    (R.development.datum s).P j ≤ ENNReal.ofReal (B j)
  /-- `Λ⁻¹ e ≤ g(t) ≤ Λ e` in the labels. -/
  comparable : ∀ t ∈ Ico 0 d, MetricWeights.Comparable (R.product.leafMetric t) Λ
  /-- `‖Ric(g(t))‖₂ ≤ K`. -/
  ricci : ∀ s : interval R.positive, s.val < d → Coulomb.IsRicci (R.development.datum s).metric K
  /-- The phase chart comparison `C_Φ` at the times before d. -/
  charts : ∀ r (h₀ : 0 < r) (hr : r < d), ChartComparison (R.restrict h₀ hr.le).phases Cφ
  /-- The connection bounds on the positive compact prefixes of `[0,d)`. -/
  connection : ∀ r (h₀ : 0 < r) (hr : r < d), (R.restrict h₀ hr.le).product.ConnectionBounds m

/-- (B3) and (B4) on the prefix `[0,r]`, with the values `Φ₃(r)` and `Φ₄(r)` of
`st:strategyoftheproof:bootstrap` for any convention of the null faces, give the connection bounds
of the restricted product. The independent lowered entries are used in all terms. -/
theorem connection_of_bootstrap (R : SelectedProduct.{u} N D d) {r : ℝ} (h₀ : 0 < r) (hr : r ≤ d)
    (𝒯 : R.slab.Convention) {m : ℝ} (hm : 0 ≤ m) (h₃ : R.slab.Φ 𝒯 b3 h₀ hr ≤ ENNReal.ofReal m)
    (h₄ : R.slab.Φ 𝒯 b4 h₀ hr ≤ ENNReal.ofReal m) :
    (R.restrict h₀ hr).product.ConnectionBounds m := by
  refine (Strategy.NormalGraph.connection_bounds_iff (R.restrict h₀ hr).slab
    (Coulomb.TimeRecord.framed_labels (R.restrict h₀ hr).framed)).mpr ⟨hm,h₃,le_trans ?_ h₄⟩
  change _ ≤ (R.slab.restrict h₀ hr).quantity (𝒯 r h₀ hr) b4
  simp only [Strategy.Slab.quantity,add_assoc]
  exact add_le_add le_rfl le_self_add

variable {R : SelectedProduct.{u} N D d} {Λ K Cφ H m : ℝ} {B : ℕ → ℝ}

/-- The conditions as in the text, with (B3) and (B4) themselves on every positive compact prefix
of `[0,d)`. -/
theorem Crossable.of_bootstrap (hH : 0 ≤ H) (hm : 0 ≤ m)
    (h₁ : ∀ s : interval R.positive, s.val < d → (∀ p, (R.development.datum s).metric.tensorNorm
      (Tensor.ofFormField (R.development.datum s).k p) ≤ H) ∧
        ∀ j, (R.development.datum s).P j ≤ ENNReal.ofReal (B j))
    (h₂ : ∀ t ∈ Ico 0 d, MetricWeights.Comparable (R.product.leafMetric t) Λ)
    (h₃ : ∀ s : interval R.positive, s.val < d →
      Coulomb.IsRicci (R.development.datum s).metric K)
    (h₄ : ∀ r (h₀ : 0 < r) (hr : r < d), ChartComparison (R.restrict h₀ hr.le).phases Cφ)
    (h₅ : ∀ r (h₀ : 0 < r) (hr : r < d), ∃ 𝒯 : R.slab.Convention,
      R.slab.Φ 𝒯 b3 h₀ hr.le ≤ ENNReal.ofReal m ∧ R.slab.Φ 𝒯 b4 h₀ hr.le ≤ ENNReal.ofReal m) :
    Crossable R Λ K Cφ H m B where
  second s hs := (RestartFamily.lengthSup_le_iff hH).mpr (h₁ s hs).1
  sizes s hs := (h₁ s hs).2
  comparable := h₂
  ricci := h₃
  charts := h₄
  connection r h₀ hr := by
    obtain ⟨𝒯,h,h'⟩ := h₅ r h₀ hr
    exact connection_of_bootstrap R h₀ hr.le 𝒯 hm h h'

/-- A selected product is a closed member of the family of `st:fd208-1:restart-family`. -/
def memberOf (R : SelectedProduct.{u} N D d) : Witness.{0,0,0,u} D.space.datum d :=
  .of R.development R.framed.smooth R.framed.admissible (.inr rfl)

theorem Crossable.bounded (h : Crossable R Λ K Cφ H m B) : (memberOf R).Bounded H B :=
  fun s hs => ⟨h.second s hs,h.sizes s hs⟩

end Curvature.Terminal.ReferenceCrossing
