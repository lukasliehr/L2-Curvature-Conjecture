import Curvature.LowReference.UnitBudgets.LeafSizes
import Curvature.Terminal.Entry.Result

/-!
# The supremum of the second form on the leaves of a provisional product

For `st:fd180-6:budgets`. The norm `‖k(s)‖_{L^∞(Σ_s)}` in the geometric convention of
`st:fm198-1:physical-data`(2) is the supremum norm of the array `(k_ij)` of the frame components on
the leaf `{s} × ℝ³` of the framed product in the labels. In particular it is the norm of the second
form in the intrinsic budgets.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference.Selected.SelectedProduct

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Coulomb.TimeRecord (Prefix)
open DivCurl (arrayNorm)
open Harmonic (X)
open Initial.Annulus (Parameters)
open Optical.Lapse (Framed)
open Restart.GraphSlab (interval lengthSup)
open Terminal (InputChoices PreparedInput)

local notation "S₃" => 𝓘(ℝ,X)

universe u

/-- The length of the second form of a leaf in the labels has the same supremum. -/
private theorem sup_of_slice (L : MaximalData) (e : Diffeomorph S₃ S₃ X L.M ∞)
    {g k : BilinearField S₃ X} (hg : IsRiemannian S₃ g)
    (h₁ : inducedField S₃ S₃ e L.g = g) (h₂ : inducedField S₃ S₃ e L.k = k) :
    lengthSup L = ⨆ x, ENNReal.ofReal (hg.tensorNorm (Tensor.ofFormField k x)) := by
  have he (x : X) : hg.tensorNorm (Tensor.ofFormField k x) =
      L.metric.tensorNorm (Tensor.ofFormField L.k (e x)) := by
    rw [IsometricPullback.form e h₂,IsometricPullback.tensorNorm e hg L.metric h₁]
  simp_rw [he]
  exact (Function.Surjective.iSup_comp e.surjective fun y =>
    ENNReal.ofReal (L.metric.tensorNorm (Tensor.ofFormField L.k y))).symm

/-- For a continuous function on `ℝ³` the essential supremum for the leaf measure is the
supremum. -/
private theorem leaf_top {a s : ℝ} (B : Framed a) (hs : s ∈ Icc 0 a) {f : X → ℝ}
    (hf : Continuous f) : eLpNorm f ⊤ (B.leaf s) = ⨆ x, ‖f x‖ₑ := by
  rw [B.leaf_volume hs]
  haveI : (Harmonic.volumeMeasure (B.leaf_riemannian hs)).IsOpenPosMeasure :=
    ⟨fun _ ho hn => (Coarea.volume_open_pos (EuclideanSpace.basisFun (Fin 3) ℝ)
      (B.leaf_riemannian hs) ho hn).ne'⟩
  rw [eLpNorm_exponent_top,eLpNormEssSup]
  exact SliceMeasurable.essSup_eq_iSup _ hf.enorm.lowerSemicontinuous

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p} {N : BufferNumbers} {D : PreparedInput P} {a : ℝ}
    (R : SelectedProduct.{u} N D a)

/-- `‖k(s)‖_{L^∞(Σ_s)}` is the supremum norm of the components in the frame of the labels, for every
framed product with the components of the selected product. -/
theorem second_sup {B : Framed a} (h : Prefix R.product B) (s : interval R.positive) :
    letI : MeasurableSpace R.M := borel R.M
    haveI : BorelSpace R.M := ⟨rfl⟩
    eLpNorm (R.development.secondLength s) ⊤ (R.development.volume s) =
      B.leafSize s.val ⊤ B.secondArray := by
  letI : MeasurableSpace R.M := borel R.M
  haveI : BorelSpace R.M := ⟨rfl⟩
  obtain ⟨l₁,l₂,-⟩ := R.leaf_tensors.1 s
  have hz (x : X) : ((s.val,x) : Bel.ChartPoint) ∈ Optical.Lapse.slab a := ⟨s.property,mem_univ x⟩
  have e₁ : B.leafMetric s.val = R.product.leafMetric s.val := funext fun x => h.g (hz x)
  have e₂ : framedSecond B s.val = framedSecond R.product s.val := by
    funext x
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    exact (Framed.product_k _ (s.val,x) v w).trans
      ((h.k (hz x) v w).trans (Framed.product_k _ (s.val,x) v w).symm)
  have h₁ := Terminal.Entry.leaf_sup R.development s
  have h₂ := sup_of_slice (R.development.datum s) (R.development.slice s)
    (B.leaf_riemannian s.property) (l₁.symm.trans e₁.symm) (l₂.symm.trans e₂.symm)
  have hf : Continuous fun x : X => arrayNorm fun q : Fin 3 × Fin 3 => B.kk q.1 q.2 (s.val,x) := by
    refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun q _ => ?_)
    exact (((B.kk_smooth q.1 q.2).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) hz).pow 2)
  refine (h₁.trans h₂).trans (Eq.trans (iSup_congr fun x => ?_) (leaf_top B s.property hf).symm)
  exact (congrArg ENNReal.ofReal (B.K_eq s.property x)).trans
    (Real.enorm_of_nonneg (DivCurl.arrayNorm_nonneg _)).symm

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

/-- The supremum norm of the second form in the recovery slab of the normal record is
`‖k(s)‖_{L^∞(Σ_s)}` on the full leaf of the product. -/
theorem normal_second (s : (h.normalRecord hδ R).reference.framed.J) :
    letI : MeasurableSpace R.product.M := borel R.product.M
    haveI : BorelSpace R.product.M := ⟨rfl⟩
    eLpNorm (R.product.development.secondLength ⟨s.val,s.property⟩) ⊤
        (R.product.development.volume ⟨s.val,s.property⟩) =
      (h.normalRecord hδ R).reference.framed.slab.leaves.slice ⊤
        (Recovery.secondField (h.normalRecord hδ R).reference.jet.euclidean) s := by
  have h₁ := R.product.second_sup R.product.label_prefix ⟨s.val,s.property⟩
  have h₂ := (h.normalRecord hδ R).jetData.slice_pulled
    (h.normalRecord hδ R).jetData.toFramed.secondArray ⊤ s
  have h₃ := congrArg (fun U => (h.normalRecord hδ R).reference.framed.slab.leaves.slice ⊤ U s)
    (h.normalRecord hδ R).jetData.second_pulled
  exact h₁.trans (h₃.trans h₂).symm

end Curvature.NormalRecord.PrefixParameters.Admissible
