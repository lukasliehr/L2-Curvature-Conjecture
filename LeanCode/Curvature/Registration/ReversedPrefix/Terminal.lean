import Curvature.Registration.Reversal
import Curvature.Registration.SmallGraph.Acceleration.Normal

/-!
# Reversal at a labelled initial face

For `st:fd217-1:registration`, a reversed product uses the original
initial labels at its terminal time. Its second form changes sign.
In the normal acceleration two changes of sign cancel, also on the
faces where the coordinate derivative is taken within the chart.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Physical

open Harmonic (X)
open Temporal (Leaf inclusion ambient)
open SmallGraph (acceleration)
local notation "S" => 𝓘(ℝ,X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] [IsManifold S ∞ N]
    {J : Time.Domain} {g : BilinearField I M} {t : M → ℝ} {F : ℝ × N → M}
    {b : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Physical I g J t F 0 b γ)

theorem reverse_slice_top (c : J) (hc : c.val = b) (x : N) :
    letI := h.reflection.charts (t := t)
    letI := h.reflection.manifold (t := t)
    (h.reverse.slice c x).val = F (0,x) := by
  letI := h.reflection.charts (t := t)
  letI := h.reflection.manifold (t := t)
  rw [h.reverse.slice_apply,h.reverse_labels,hc,zero_add,sub_self]

theorem reverse_terminal (c : J) (hc : c.val = b) :
    letI := h.reflection.charts (t := t)
    letI := h.reflection.manifold (t := t)
    let e := h.reverse.slice c
    inducedField S S e (inducedField S I (inclusion J (h.reflection.clock t) c) g) =
      h.param.metric 0 ∧
    inducedField S S e (h.reverse.second c) = -h.param.second h.space 0 := by
  letI := h.reflection.charts (t := t)
  letI := h.reflection.manifold (t := t)
  have he : ambient (h.reflection.labels F) c.val = ambient F 0 :=
    funext (h.reverse_slice_top c hc)
  constructor
  · rw [← h.reverse.slice_metric,Temporal.Parametrization.metric,he]
    rfl
  · rw [← h.reverse.second_pullback]
    change Hypersurface.secondForm S I h.space.slab.metric.toSmoothMetric
      (ambient (h.reflection.labels F) c.val)
      (fun p => normal I g (h.reflection.clock t) (ambient (h.reflection.labels F) c.val p)) = _
    rw [he]
    simp only [h.reverse_normal]
    exact Reversal.second_neg h.space.slab.metric.toSmoothMetric (ambient F 0)
      (fun p => normal I g t (ambient F 0 p))

omit [T2Space M] [SecondCountableTopology M] in
private theorem covariant_neg (hg : SmoothMetric I g)
    (Y : ∀ p : M, TangentSpace I p) (p : M) :
    hg.vectorDerivative (-Y) p (-Y p) = hg.vectorDerivative Y p (Y p) := by
  have he : vectorEntry I p (-Y) = -vectorEntry I p Y := by
    funext z
    exact map_neg _ _
  have hx := (extChartAt I p).map_source (mem_extChartAt_source p)
  unfold SmoothMetric.vectorDerivative vectorDerivativeInChart
  simp only [he,fderivWithin_neg (uniqueDiffOn_extChartAt_target _ _ hx),
    Pi.neg_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,add_apply,
    map_neg,neg_apply]
  rw [← map_neg,neg_add_rev,neg_neg,neg_neg,add_comm]

theorem reverse_acceleration (p : M) :
    letI := h.reflection.charts (t := t)
    letI := h.reflection.manifold (t := t)
    acceleration h.reverse p = acceleration h p := by
  letI := h.reflection.charts (t := t)
  letI := h.reflection.manifold (t := t)
  have hn : normal I g (h.reflection.clock t) = -normal I g t := funext h.reverse_normal
  unfold acceleration
  rw [hn]
  exact covariant_neg h.space.slab.metric.toSmoothMetric _ p

end Curvature.Registration.Physical
