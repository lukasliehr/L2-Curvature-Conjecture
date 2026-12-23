import Curvature.Geometry.IsometricPullbacks.Intrinsic
import Curvature.LowReference.Forcing.LapseInput
import Curvature.LowReference.Normal.Result
import Curvature.Terminal.WindowSize

/-!
# Intrinsic sizes of the leaves of a provisional product

For `st:fd180-6:budgets`. The quantity `P_j(Σ_s)` of `st:zp-s001:initial-size` is formed on the full
leaf of the spacetime with its induced metric and second form. The recovery norms use the leaf
`{s} × ℝ³` of the framed product in the labels. The slice map is an isometry between the two leaves
which pulls the second form back to the second form, so all sizes agree. Hence the geometric cap
quantity `m + P_j(Σ_s)` of the intrinsic budgets is the one of the product.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference.Selected.SelectedProduct

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Coulomb.TimeRecord (Prefix)
open Harmonic (X)
open Initial.Annulus (Parameters)
open Optical.Lapse (Framed)
open Restart.GraphSlab (interval)
open Terminal (InputChoices PreparedInput)

local notation "S₃" => 𝓘(ℝ,X)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p} {N : BufferNumbers} {D : PreparedInput P} {a : ℝ}
    (R : SelectedProduct.{u} N D a)

private theorem size_of_slice (L : MaximalData) (e : Diffeomorph S₃ S₃ X L.M ∞)
    {g k : BilinearField S₃ X} (hg : IsRiemannian S₃ g)
    (hk : Coarea.RegularTensor S₃ Initial.basis ∞ (Tensor.ofFormField k))
    (h₁ : inducedField S₃ S₃ e L.g = g) (h₂ : inducedField S₃ S₃ e L.k = k) (m : ℕ) :
    hg.intrinsicSize hk m = L.P m :=
  IsometricPullback.intrinsicSize e hg L.metric h₁ hk L.k_regular.coarea h₂ m

/-- `P_m(Σ_s)` is the intrinsic size of the leaf metric and the second form in the labels, for every
framed product with the components of the selected product. -/
theorem leafSize_labels {B : Framed a} (h : Prefix R.product B) (s : interval R.positive)
    {g k : BilinearField S₃ X} (hg : IsRiemannian S₃ g)
    (hk : Coarea.RegularTensor S₃ Initial.basis ∞ (Tensor.ofFormField k))
    (h₁ : g = B.leafMetric s.val) (h₂ : k = framedSecond B s.val) (m : ℕ) :
    hg.intrinsicSize hk m = R.development.leafSize s m := by
  obtain ⟨l₁,l₂,-⟩ := R.leaf_tensors.1 s
  have hz (x : X) : ((s.val,x) : Bel.ChartPoint) ∈ Optical.Lapse.slab a := ⟨s.property,mem_univ x⟩
  have e₁ : B.leafMetric s.val = R.product.leafMetric s.val := funext fun x => h.g (hz x)
  have e₂ : framedSecond B s.val = framedSecond R.product s.val := by
    funext x
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    exact (Framed.product_k _ (s.val,x) v w).trans
      ((h.k (hz x) v w).trans (Framed.product_k _ (s.val,x) v w).symm)
  exact size_of_slice (R.development.datum s) (R.development.slice s) hg hk
    (l₁.symm.trans (e₁.symm.trans h₁.symm)) (l₂.symm.trans (e₂.symm.trans h₂.symm)) m

end Curvature.LowReference.Selected.SelectedProduct

namespace Curvature.NormalRecord.PrefixParameters.Admissible

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold
attribute [local instance] Time.Domain.charts Time.Domain.manifold

open Initial.Annulus (Parameters)
open LowReference.Selected (SignedDatum)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {V : PrefixParameters p} (h : V.Admissible.{u}) {η₀ : ℝ} {hη : η₀ ∈ Ioc (0:ℝ) 1}
    {Y : SignedDatum A (h.signedNumbers hη)} (hδ : max Y.η Y.β ≤ V.δpre)
    {hY : Y.Prepared V.common.cap.input} {S : ℝ} (R : Y.ProvisionalProduct.{u} hY S)

/-- The intrinsic size of a leaf of the recovery slab of the normal record is `P_m(Σ_s)` for the
full leaf of the product at the same time. -/
theorem normal_leaf (m : ℕ) (s : (h.normalRecord hδ R).reference.framed.J) :
    ((h.normalRecord hδ R).reference.jet.euclidean.spatial
      ((h.normalRecord hδ R).reference.framed.slab.level s)).intrinsicSize
        ((h.normalRecord hδ R).reference.framed.slab.leafForm_regular s) m =
      R.product.development.leafSize ⟨s.val,s.property⟩ m :=
  R.product.leafSize_labels R.product.label_prefix ⟨s.val,s.property⟩ _ _
    ((h.normalRecord hδ R).jetData.product_metric s)
      ((h.normalRecord hδ R).jetData.product_second s) m

/-- The geometric cap quantity of the recovery slab of the normal record is `η + P_m(Σ_s)`. -/
theorem normal_size (η : ℝ) (m : ℕ) (s : (h.normalRecord hδ R).reference.framed.J) :
    (h.normalRecord hδ R).reference.framed.slab.geometricSize η m s =
      ENNReal.ofReal η + R.product.development.leafSize ⟨s.val,s.property⟩ m :=
  congrArg (ENNReal.ofReal η + ·) (h.normal_leaf hδ R m s)

end Curvature.NormalRecord.PrefixParameters.Admissible
