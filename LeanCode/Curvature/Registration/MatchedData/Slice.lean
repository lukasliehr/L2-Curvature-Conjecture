import Curvature.Registration.MatchedData.Points
import Curvature.Measure.Coarea.SpacetimeChart.Restriction

/-!
# The reference metric in a fixed spatial chart

Definition 32.15 (`st:fm034-2:matched-data`). The slice chart and
its inverse take values in the original full leaf. The restriction
of the inverse differential to the spatial slots is valid also on
the terminal face.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)

namespace CapReference
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [SecondCountableTopology M]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {τ : M → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J τ s)] [∀ s : J, IsManifold S ∞ (Leaf J τ s)]
    (R : CapReference p I g J τ)

def labels (a : J) (q : Leaf J τ a) := Einstein.spacePart (R.y.toFun q.val)

theorem labels_smooth (a : J) :
    ContMDiffOn S S ∞ (R.labels a) ((inclusion J τ a) ⁻¹' R.y.source) :=
  spaceProjection.contDiff.contMDiff.comp_contMDiffOn
    (R.smooth.comp (R.leaf a).contMDiffOn (mapsTo_preimage _ _))

theorem label_insert (a : J) {q : Leaf J τ a} (hq : q.val ∈ R.y.source) :
    Einstein.point a.val (R.labels a q) = R.y.toFun q.val := by
  have he := (R.time q.val hq).trans q.property
  simpa only [he,labels] using Einstein.point_spacePart (R.y.toFun q.val)

def sliceMap (a : J) (r : ℝ)
    (hm : MapsTo (Einstein.point a.val) (ball (0:X) r) R.y.target) :
    PartialEquiv X (Leaf J τ a) where
  source := ball 0 r
  target := (inclusion J τ a) ⁻¹' R.y.source ∩ R.labels a ⁻¹' ball 0 r
  toFun := R.atTime a
  invFun := R.labels a
  map_source' x hx := by
    refine ⟨?_,?_⟩
    · change (R.atTime a x).val ∈ R.y.source
      rw [R.atTime_apply a (hm hx)]
      exact R.y.map_target' (hm hx)
    · rw [mem_preimage,labels,R.atTime_apply a (hm hx),R.y.right_inv' (hm hx),
        Einstein.spacePart_point]
      exact hx
  map_target' _ hq := hq.2
  left_inv' x hx := by
    rw [labels,R.atTime_apply a (hm hx),R.y.right_inv' (hm hx),Einstein.spacePart_point]
  right_inv' q hq := by
    apply Subtype.ext
    rw [R.atTime_apply a (hm hq.2),R.label_insert a hq.1]
    exact R.y.left_inv' hq.1

theorem slice_open (a : J) (r : ℝ) (hm : MapsTo (Einstein.point a.val) (ball (0:X) r) R.y.target) :
    IsOpen (R.sliceMap a r hm).target :=
  (R.labels_smooth a).continuousOn.isOpen_inter_preimage
    (R.source_open.preimage (R.leaf a).continuous) isOpen_ball

theorem labels_injective (a : J) (r : ℝ)
    (hm : MapsTo (Einstein.point a.val) (ball (0:X) r) R.y.target)
    (x : Leaf J τ a) (hx : x ∈ (R.sliceMap a r hm).target) :
    Function.Injective (mfderiv S S (R.labels a) x) := by
  let U := (R.sliceMap a r hm).target
  let A := Einstein.point a.val
  have hU : U ∈ 𝓝 x := (R.slice_open a r hm).mem_nhds hx
  have he : R.y.invFun ∘ A ∘ R.labels a =ᶠ[𝓝 x] inclusion J τ a := by
    filter_upwards [hU] with q hq
    exact (congrArg R.y.invFun (R.label_insert a hq.1)).trans (R.y.left_inv' hq.1)
  have h₁ := ((R.labels_smooth a).contMDiffAt
    ((R.source_open.preimage (R.leaf a).continuous).mem_nhds hx.1)).mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt S D₄ A (R.labels a x) :=
    ((point_smooth _).differentiable (by simp) _).mdifferentiableAt
  have hA := h₂.comp x h₁
  have hmap : MapsTo (A ∘ R.labels a) U R.y.target := fun _ hq => hm hq.2
  have H := mfderivWithin_comp x ((R.inverse_smooth _ (hmap hx)).mdifferentiableWithinAt (by simp))
    hA.mdifferentiableWithinAt hmap ((R.slice_open a r hm).uniqueMDiffWithinAt hx)
  rw [mfderivWithin_of_mem_nhds hU,he.mfderiv_eq,mfderivWithin_of_mem_nhds hU,
    mfderiv_comp _ h₂ h₁] at H
  intro u v huv
  apply R.immersion a x
  rw [H]
  exact congrArg (capParamD I R.y (A (R.labels a x))) (congrArg (mfderiv S D₄ A _) huv)

theorem atTime_smooth (a : J) (r : ℝ)
    (hm : MapsTo (Einstein.point a.val) (ball (0:X) r) R.y.target) :
    ContMDiffOn S S ∞ (R.atTime a) (ball (0:X) r) :=
  Coarea.SpacetimeChart.smooth_inverse (R.sliceMap a r hm) (R.slice_open a r hm)
    ((R.labels_smooth a).mono inter_subset_left) (R.labels_injective a r hm)

def sliceChart (a : J) (r : ℝ)
    (hm : MapsTo (Einstein.point a.val) (ball (0:X) r) R.y.target) :
    MetricCoordinates S (Leaf J τ a) := by
  refine ⟨R.sliceMap a r hm,?_,isOpen_ball.uniqueDiffOn,R.slice_open a r hm,
    (R.atTime_smooth a r hm).of_le (by simp),
    ((R.labels_smooth a).mono inter_subset_left).of_le (by simp)⟩
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  exact isOpen_ball.measurableSet

theorem slice_form (a : J) (r : ℝ)
    (hm : MapsTo (Einstein.point a.val) (ball (0:X) r) R.y.target)
    {x : X} (hx : x ∈ ball (0:X) r) (v w : X) :
    (R.sliceChart a r hm).form (inducedField S I (inclusion J τ a) g) x v w =
      R.G (Einstein.point a.val x) (Einstein.point 0 v) (Einstein.point 0 w) := by
  let C := R.sliceChart a r hm
  let A := Einstein.point a.val
  let B := Einstein.spacetime.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ X)
  have hd : HasFDerivAt A B x :=
    Einstein.spacetime.toContinuousLinearMap.hasFDerivAt.comp x
      ((hasFDerivAt_const (𝕜 := ℝ) a.val x).prodMk (hasFDerivAt_id _))
  have hC : C.source ∈ 𝓝 x := isOpen_ball.mem_nhds hx
  have he : inclusion J τ a ∘ C.toFun =ᶠ[𝓝 x] R.y.invFun ∘ A :=
    eventually_of_mem hC fun _ hz => R.atTime_apply a (hm hz)
  have h₁ := (C.parametrization.contMDiffAt hC).mdifferentiableAt one_ne_zero
  have h₂ := (R.inverse_smooth _ (hm hx)).mdifferentiableWithinAt (by simp)
  have H := mfderivWithin_comp x h₂ hd.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
    hm (isOpen_ball.uniqueDiffOn x hx).uniqueMDiffWithinAt
  erw [mfderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hx),← he.mfderiv_eq,mfderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hx),
    mfderiv_eq_fderiv,hd.fderiv,mfderiv_comp _ ((R.leaf a).mdifferentiable (by simp) _) h₁] at H
  rw [MetricCoordinates.form_apply,inducedField_apply]
  change g (inclusion J τ a (C.toFun x))
    ((mfderiv S I (inclusion J τ a) (C.toFun x)).comp (C.paramD x) v)
    ((mfderiv S I (inclusion J τ a) (C.toFun x)).comp (C.paramD x) w) = _
  erw [MetricCoordinates.paramD,mfderivWithin_of_mem_nhds hC,H,
    show inclusion J τ a (C.toFun x) = _ from he.self_of_nhds]
  rfl

variable (hs : p.σ = -1) (a : J) (ha : a.val ∈ Icc (-(1/2)) 0)

include hs ha in
theorem point_mem {x : X} (hx : x ∈ ball (0:X) p.R) : Einstein.point a.val x ∈ p.Q :=
  p.Q₁_subset hs (CapParameters.mem_box.mpr
    ⟨ha,(show ‖x‖ < p.R by simpa using hx).le.trans p.R_lt.le⟩)

def sliceCoordinates (hs : p.σ = -1) (a : J) (ha : a.val ∈ Icc (-(1/2)) 0) :=
  R.sliceChart a p.R (fun _ hx => R.contains (point_mem hs a ha hx))

theorem slice_apply {x : X} (hx : x ∈ ball (0:X) p.R) :
    ((R.sliceCoordinates hs a ha).toFun x).val = R.y.invFun (Einstein.point a.val x) :=
  R.atTime_apply a (R.contains (point_mem hs a ha hx))

theorem slice_compare {x : X} (hx : x ∈ ball (0:X) p.R) (v : X) :
    p.M⁻¹ * ‖v‖ ^ 2 ≤ (R.sliceCoordinates hs a ha).form
      (inducedField S I (inclusion J τ a) g) x v v ∧
    (R.sliceCoordinates hs a ha).form (inducedField S I (inclusion J τ a) g) x v v ≤
      p.M * ‖v‖ ^ 2 := by
  unfold sliceCoordinates
  rw [R.slice_form _ _ _ hx]
  exact R.compare _ (point_mem hs a ha hx) v

end CapReference
end Curvature.Registration
