import Curvature.Bel.Phase.PatchIntegral
import Curvature.Measure.CoordinateDensity.Scalar
import Curvature.Optical.FixedFace.Current.HalfLeaf
import Curvature.Optical.FixedFace.Plane

/-!
# The volume, the normal and the area of the half leaf

For `st:fd109-1:cutoff-flux`. The coordinate volume of the leaf metric is the leaf measure, so
norms over the half leaf are at most norms over the leaf. The outward unit normal at the face
`w = v` is the preimage of `V = b∇U`, and the area of the face is the section area `dA_t`.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace.Charts

open Bel (ChartPoint ChartSpace)
open Bel.Phase (split measurePreserving_split)
open Chart (Form)
open Cylinder (Base)
open Heat.Plane (X)

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) {t v : ℝ} {z : Base}

/-- The coordinate volume of the leaf metric. -/
abbrev leafVolume (t : ℝ) (D : Set Base) : Measure Base :=
  Chart.metricVolume (ProductDivergence.full 2) (C.leafForm t) D

private theorem density_preserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {ρ : β → ℝ≥0∞} (hρ : Measurable ρ) :
    MeasurePreserving f (μ.withDensity fun x => ρ (f x)) (ν.withDensity ρ) := by
  refine ⟨hf.measurable,Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hf.measurable hA,withDensity_apply _ (hf.measurable hA),
    withDensity_apply _ hA,hf.setLIntegral_comp_preimage hA hρ]

theorem split_full (i : Fin 3) :
    split (ProductDivergence.full 2 i) = EuclideanSpace.single i 1 := by
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [ProductDivergence.full_zero]
    ext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [split,Bel.LevelCoordinate.insert]
  · rw [ProductDivergence.full_succ]
    ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [split,Bel.LevelCoordinate.insert]
    · simp [split,Bel.LevelCoordinate.insert,Sobolev.axis,Pi.single_apply]

variable (ht : t ∈ Icc 0 S)
include ht

/-- The chart carries the coordinate volume to the leaf measure. -/
theorem leaf_preserving : MeasurePreserving (C.Φ t) (C.leafVolume t univ) (B.leaf t) := by
  let ψ : Diffeomorph 𝓘(ℝ,ChartSpace) 𝓘(ℝ,ChartSpace) ChartSpace ChartSpace ∞ :=
    split.symm.toDiffeomorph.trans (C.Φ t)
  have hψ (z : Base) : ψ (split z) = C.Φ t z := congrArg (C.Φ t) (split.symm_apply_apply z)
  have hR := CoordinateDensity.pullback_riemannian (d := 3) (B.leaf_riemannian ht) ψ
  have hd (z w : Base) : mfderiv 𝓘(ℝ,ChartSpace) 𝓘(ℝ,ChartSpace) ψ (split z) (split w) =
      fderiv ℝ (C.Φ t) z w := by
    rw [mfderiv_eq_fderiv]
    have h₁ : HasFDerivAt (C.Φ t) (fderiv ℝ (C.Φ t) z) (split.symm (split z)) := by
      rw [split.symm_apply_apply]
      exact ((C.slice_contDiff t).differentiable (by simp) z).hasFDerivAt
    refine (DFunLike.congr_fun (h₁.comp (split z) split.symm.hasFDerivAt).fderiv (split w)).trans ?_
    exact congrArg (fderiv ℝ (C.Φ t) z) (split.symm_apply_apply w)
  have hρ (z : Base) : Chart.rootDet (ProductDivergence.full 2) (C.leafForm t z) =
      CoordinateDensity.density (CoordinateDensity.pullback (B.leafMetric t) ψ) (split z) := by
    rw [Chart.rootDet,CoordinateDensity.density]
    congr 2
    ext i j
    rw [Chart.gram_apply,CoordinateDensity.matrix_apply,CoordinateDensity.pullback_apply,
      ← split_full i,← split_full j,hd,hd,hψ]
    rfl
  have hm : Measurable fun x => ENNReal.ofReal (CoordinateDensity.density (d := 3)
      (CoordinateDensity.pullback (B.leafMetric t) ψ) x) :=
    (CoordinateDensity.density_smooth hR).continuous.measurable.ennreal_ofReal
  have h₁ := density_preserving measurePreserving_split hm
  have h₂ := CoordinateDensity.measurePreserving (d := 3) (B.leaf_riemannian ht) ψ
    (EuclideanSpace.basisFun (Fin 3) ℝ)
  have h₃ := h₂.comp h₁
  have h₄ : (ψ ∘ split : Base → ChartSpace) = C.Φ t := funext hψ
  rw [h₄] at h₃
  have h₅ : C.leafVolume t univ = (volume.prod volume : Measure Base).withDensity fun z =>
      ENNReal.ofReal (CoordinateDensity.density (d := 3)
        (CoordinateDensity.pullback (B.leafMetric t) ψ) (split z)) := by
    change (volume.restrict univ).withDensity _ = _
    rw [Measure.restrict_univ]
    simp only [hρ]
    rfl
  rw [h₅,B.leaf_volume ht]
  exact h₃

/-- Norms over the half leaf are at most the norms over the leaf. -/
theorem half_norm {F : Type*} [NormedAddCommGroup F] (f : ChartSpace → F) (p : ℝ≥0∞) :
    eLpNorm (fun z => f (C.Φ t z)) p (C.leafVolume t (half v)) ≤ eLpNorm f p (B.leaf t) := by
  have hm : MeasurableEmbedding (C.Φ t) := (C.Φ t).toHomeomorph.measurableEmbedding
  have hle : C.leafVolume t (half v) ≤ C.leafVolume t univ := by
    have hs : MeasurableSet (half v) := measurableSet_Iic.prod MeasurableSet.univ
    change (volume.restrict (half v)).withDensity _ ≤ (volume.restrict univ).withDensity _
    rw [← restrict_withDensity hs,Measure.restrict_univ]
    exact Measure.restrict_le_self
  refine (eLpNorm_mono_measure _ hle).trans_eq ?_
  rw [← (C.leaf_preserving ht).map_eq,hm.eLpNorm_map_measure]
  rfl

/-- The chart straightens the levels of `U`. -/
theorem level_deriv (z u : Base) : C.dU (C.onLeaf t z) (0,fderiv ℝ (C.Φ t) z u) = u.1 := by
  have h := C.onLeaf_deriv ht (Lapse.Framed.regular C.smooth) z u
  have he : (fun z => C.U (C.onLeaf t z)) = fun z : Base => z.1 := funext fun z => C.level t ht z
  rw [he] at h
  refine h.symm.trans ?_
  rw [(hasFDerivAt_fst (𝕜 := ℝ) (p := z)).fderiv]
  rfl

omit ht in
/-- The coordinates of the unit normal `V`. -/
def leafNormal (t : ℝ) (z : Base) : Base := (fderiv ℝ (C.Φ t) z).inverse (V B C.U (C.onLeaf t z))

omit ht in
theorem push_normal (z : Base) :
    fderiv ℝ (C.Φ t) z (C.leafNormal t z) = V B C.U (C.onLeaf t z) :=
  (C.slice_invertible t z).self_apply_inverse _

theorem leaf_upper (v : ℝ) :
    ProductDivergence.UpperNormal (C.leafForm t) v fun y => C.leafNormal t (v,y) := by
  intro y
  have hp := C.onLeaf_mem ht (v,y)
  have h (u : Base) : C.leafForm t (v,y) (C.leafNormal t (v,y)) u =
      b B C.U (C.onLeaf t (v,y)) * u.1 := by
    rw [leafForm_apply,push_normal,C.V_pair hp,C.level_deriv ht]
  have h₁ : C.leafForm t (v,y) (C.leafNormal t (v,y)) (C.leafNormal t (v,y)) = 1 := by
    rw [leafForm_apply,push_normal,C.V_unit hp]
  refine ⟨⟨h₁,fun w => (h _).trans (mul_zero _)⟩,?_⟩
  rw [h] at h₁
  exact pos_of_mul_pos_right (h₁ ▸ one_pos) (C.b_pos hp).le

omit ht in
/-- The area of the face in the leaf coordinates is the section area. -/
theorem leaf_area {s : ℝ} (hs : s ∈ Ioc 0 S) (ht : t ∈ Icc 0 s) :
    ProductDivergence.faceArea (C.leafForm t) v = (C.plane v hs).area t := by
  change Measure.withDensity _ _ = Measure.withDensity _ _
  congr 1
  funext y
  rw [Heat.Plane.Comparable.ρ,Chart.rootDet]
  congr 3
  ext i j
  have h : ((C.plane v hs).P t).g y = C.gamma v (t,y) := C.sections_eq v hs ht y
  rw [Heat.Plane.Comparable.matrix,Matrix.of_apply,Chart.gram_apply,h,
    ProductDivergence.induced_apply,leafForm_apply,gamma_apply,
    ProductDivergence.planar_apply,ProductDivergence.planar_apply]
  rfl

end Curvature.Optical.FixedFace.Charts
