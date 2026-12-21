import Curvature.Introduction.Development.Shift.Space
import Curvature.Geometry.IsometricPullbacks.Distance

/-!
# The two induced forms under translation of the clock

Steps 1–2 and 4 of `st:main:restriction`. The real clock changes by
a constant, so the unit normal along each retained level is unchanged.
The pullback calculation uses only derivatives tangent to that level.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal.Space
open Harmonic (X)
open Hypersurface (derivativeAlong secondForm)

local notation "S" => 𝓘(ℝ,X)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} {K : Time.Domain}
    [∀ r : K, ChartedSpace X (Leaf K t r)] [∀ r : K, IsManifold S ∞ (Leaf K t r)]
    (h : Space I g K t) {s : ℝ} (hs : IsLeast K.carrier s)

private theorem second_reindex {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    {r : K} (e : N ≃ₘ^∞⟮S,S⟯ Leaf K t r) :
    inducedField S S e (h.spacelike r).k =
      secondForm S I h.slab.metric.toSmoothMetric (inclusion K t r ∘ e)
        (fun p => normal I g t (e p).val) := by
  funext p
  let a := (e p).val
  let Y := fun q : Leaf K t r => chartD I a q.val (normal I g t q.val)
  have hy : MDifferentiableAt S 𝓘(ℝ,E) Y (e p) := by
    have hm : e p ∈ inclusion K t r ⁻¹' (extChartAt I a).source :=
      mem_extChartAt_source a
    exact ((h.normal_smooth r a).contMDiffAt
      (((isOpen_extChartAt_source a).preimage (h.slab.smooth r).continuous).mem_nhds hm)
      ).mdifferentiableAt (by simp)
  have hd : mfderiv S 𝓘(ℝ,E) (fun q => chartD I a (e q).val (normal I g t (e q).val)) p =
      (mfderiv S 𝓘(ℝ,E) Y (e p)).comp (mfderiv S S e p) :=
    mfderiv_comp _ hy (e.mdifferentiable (by simp) _)
  have hj := mfderiv_comp p ((h.slab.smooth r).mdifferentiable (by simp) _)
    (e.mdifferentiable (by simp) p)
  ext u v
  rw [inducedField_apply,(h.spacelike r).k_apply,Hypersurface.secondForm_apply]
  dsimp only [derivativeAlong]
  erw [hd,hj]
  rfl

include h in
omit [IsManifold I ∞ M] in
theorem shifted_metric (τ : K.rebase hs) :
    letI := shiftedCharts (t := t) hs
    inducedField S S (shiftedDiffeo (t := t) hs τ)
        (inducedField S I (inclusion K t (K.oldTime hs τ)) g) =
      inducedField S I (inclusion (K.rebase hs).toDomain (shiftedClock t s) τ) g := by
  letI := shiftedCharts (t := t) hs
  let e := shiftedDiffeo (t := t) hs τ
  change inducedField S S e (inducedField S I (inclusion K t (K.oldTime hs τ)) g) =
    inducedField S I (inclusion K t (K.oldTime hs τ) ∘ e) g
  funext p
  ext u v
  rw [inducedField_apply,inducedField_apply,inducedField_apply,
    mfderiv_comp _ ((h.slab.smooth _).mdifferentiable (by simp) _) (e.mdifferentiable (by simp) _)]
  rfl

theorem shifted_second (τ : K.rebase hs) :
    letI := shiftedCharts (t := t) hs
    letI := shiftedManifold (t := t) hs
    inducedField S S (shiftedDiffeo (t := t) hs τ) (h.spacelike (K.oldTime hs τ)).k =
      ((h.shiftedSpace hs).spacelike τ).k := by
  letI := shiftedCharts (t := t) hs
  letI := shiftedManifold (t := t) hs
  let e := shiftedDiffeo (t := t) hs τ
  change inducedField S S e (h.spacelike (K.oldTime hs τ)).k =
    secondForm S I h.slab.metric.toSmoothMetric (inclusion K t (K.oldTime hs τ) ∘ e)
      (fun p => normal I g (shiftedClock t s) (e p).val)
  rw [h.shifted_normal]
  exact h.second_reindex e

def shiftMap :
    letI := shiftedCharts (t := t) hs
    letI := shiftedManifold (t := t) hs
    h.CutMap (h.shiftedSpace hs) := by
  letI := shiftedCharts (t := t) hs
  letI := shiftedManifold (t := t) hs
  exact ⟨s,K.oldTime hs,fun _ => rfl,id,Topology.IsEmbedding.id,shiftedDiffeo hs,
    fun _ _ => rfl,h.shifted_metric hs,h.shifted_second hs⟩

end Curvature.Temporal.Space
