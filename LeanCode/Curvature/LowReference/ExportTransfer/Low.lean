import Curvature.LowReference.ExportTransfer.Correspondence
import Curvature.LowReference.LowBounds

/-!
# (LB1) and the normalized equation for the export

For `st:fd180-7:cartan`. The low estimates of the normalized member at the size `m` with the
constant `U₀` give (LB1) with the constant `3U₀` for the export with either sign, at every size
`η ≥ m`. The exported potential satisfies the equation on compact tests with `B ∈ L⁶` and
`dB ∈ L²` on every leaf.
-/

open Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.ExportTransfer.Member

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Cartan (Potential)
open Connection (Setting)
open Initial.Annulus (Parameters)
open LowReference.Selected
open Recovery (FaceFamily FramedProduct)
open Terminal (InputChoices PreparedInput)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
  {Q : InputChoices p} {N : BufferNumbers} {D₁ : PreparedInput Q}
  {R : SelectedProduct.{u} N D₁ 1}
  {E₀ H₀ M₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [TopologicalSpace H₀] [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [IsManifold I₀ ∞ M₀] {g₀ : BilinearField I₀ M₀} {t₀ : M₀ → ℝ}
  {C₀ : Setting I₀ g₀ t₀} {P : FramedProduct C₀ 0 1 2} {B₀ : Potential I₀ M₀}
  {Φ₀ : FaceFamily I₀ g₀ t₀} (h : Member R P B₀) (b : Bool) {U m : ℝ}
  (hl : LowEstimates P B₀ Φ₀ U m)
include h hl

/-- (LB1) for the export at every size `η ≥ m`. -/
theorem leafBounds {η : ℝ} (hm : m ≤ η) : haveI := (R.exported b).carrier_nonempty
    (R.exported b).cartan.framed.LeafBounds (R.exported b).potential (3 * U) η := by
  haveI := (R.exported b).carrier_nonempty
  have hU : 0 ≤ 3 * U := mul_nonneg (by norm_num) (zero_le_one.trans hl.one_le)
  have hm₀ := hl.positive.le
  exact (h.sameLeaves b (R.exported b).cartan.framed).leafBounds (h.matched b)
    (h.potential_sign b) (by gcongr) (by gcongr) hl.leafBounds

/-- The exported potential is normalized. -/
theorem normalized : haveI := (R.exported b).carrier_nonempty
    (R.exported b).cartan.framed.Normalized (R.exported b).potential := by
  haveI := (R.exported b).carrier_nonempty
  exact (h.sameLeaves b (R.exported b).cartan.framed).normalized (h.matched b)
    (h.potential_sign b) hl.normalized

end Curvature.LowReference.ExportTransfer.Member
