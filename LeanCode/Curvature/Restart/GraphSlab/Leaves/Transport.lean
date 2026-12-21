import Curvature.Graph.Intrinsic.Embedding.Normal
import Curvature.Geometry.EmbeddedClock
import Curvature.Geometry.Temporal.Second

/-!
# Transport of second forms through ambient chart extensions

Only a neighbourhood of each image point must carry a smooth
representative of the target normal. In particular a graph clock
need not be temporal on the entire wave collar.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace Module
open scoped ENNReal ContDiff Topology Manifold Real Curvature.NormalFoliation
noncomputable section

namespace Curvature.Restart.GraphSlab
open Harmonic (X)
open Graph.Clock (graphMap)
open NormalFoliation (Data)
open Temporal (Leaf inclusion)
local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,ℝ × X)
local notation "A₄" => 𝓡∂ 4

section Along

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {H K M N : Type*} [TopologicalSpace H] [TopologicalSpace K]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    [IsManifold I ∞ M] [IsManifold J ∞ N]
    {g : BilinearField I M} {g' : BilinearField J N} {t : M → ℝ}
    {Φ : M → N} {D : Time.Domain}
    [∀ s : D, ChartedSpace X (Leaf D t s)] [∀ s : D, IsManifold S ∞ (Leaf D t s)]
    (h : Temporal.Space I g D t)
    (ht : SmoothScalar I t) (hg : SmoothMetric J g')
    (hΦ : MDifferentiable I J Φ) (he : HasChartExtensions I J Φ)
    (hdim : finrank ℝ E = finrank ℝ F)
    (hiso : ∀ z u v, g z u v = g' (Φ z) (mfderiv I J Φ z u) (mfderiv I J Φ z v))
    {Z : ∀ p : N, TangentSpace J p}
    (hZ : ∀ p, ∃ Y V, VectorRepresentative J Z (Φ p) (Φ p) Y V)
    (hmap : ∀ p, mfderiv I J Φ p (normal I g t p) = Z (Φ p))

include h ht hg hΦ he hdim hiso hZ hmap

omit [∀ s : D, IsManifold S ∞ (Leaf D t s)] in
theorem normal_derivative (p : M) (u : TangentSpace I p) :
    mfderiv I J Φ p
      (h.slab.metric.toSmoothMetric.vectorDerivative (normal I g t) p u) =
    hg.vectorDerivative Z (Φ p) (mfderiv I J Φ p u) := by
  obtain ⟨_,hG⟩ := h.slab.metric.toSmoothMetric.representative_spec p
  obtain ⟨_,hG'⟩ := hg.representative_spec (Φ p)
  obtain ⟨_,_,hF⟩ := he p p (Φ p) hG.source hG'.source
  obtain ⟨_,_,hY⟩ := h.slab.metric.toSmoothMetric.smooth_normal ht h.slab.timelike p p hG.source
  obtain ⟨_,_,hY'⟩ := hZ p
  exact hF.vectorDerivative_map hG hG' hΦ hdim hiso hY hY' hmap u

theorem pull_second {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] (s : D) (e : Diffeomorph S S Y (Leaf D t s) ∞) :
    inducedField S S e (h.spacelike s).k =
      Hypersurface.secondForm S J hg (Φ ∘ (inclusion D t s ∘ e))
        (fun y => Z (Φ (inclusion D t s (e y)))) := by
  let i := inclusion D t s
  funext y
  have hi := (h.slab.smooth s).mdifferentiable (by simp) (e y)
  have he' := e.mdifferentiable (by simp) y
  have hj : MDifferentiableAt S J (Φ ∘ (i ∘ e)) y :=
    (hΦ _).comp _ (hi.comp y he')
  obtain ⟨_,_,hY⟩ := hZ (i (e y))
  have hd (v : TangentSpace S y) :
      mfderiv S J (Φ ∘ (i ∘ e)) y v =
        mfderiv I J Φ (i (e y)) (mfderiv S I i (e y) (mfderiv S S e y v)) :=
    (mfderiv_comp_apply (f := i ∘ e) y (hΦ _) (hi.comp y he') v).trans
      (congrArg (mfderiv I J Φ (i (e y))) (mfderiv_comp_apply y hi he' v))
  ext u v
  rw [inducedField_apply]
  change Hypersurface.secondForm S I h.slab.metric.toSmoothMetric i
    (fun p => normal I g t (i p)) (e y) (mfderiv S S e y u) (mfderiv S S e y v) =
    Hypersurface.secondForm S J hg (Φ ∘ (i ∘ e)) (fun w => Z ((Φ ∘ (i ∘ e)) w)) y u v
  rw [h.slab.metric.toSmoothMetric.level_secondForm ht h.slab.timelike hi,
    Hypersurface.secondForm_apply,hg.derivativeAlong_local hj hY,hd,hd,
    SmoothMetric.secondForm,hiso,normal_derivative h ht hg hΦ he hdim hiso hZ hmap]
  rfl

end Along

end Curvature.Restart.GraphSlab
