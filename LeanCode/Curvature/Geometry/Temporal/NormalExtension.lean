import Curvature.Geometry.Temporal.FullLevel

/-!
# Independence of the normal extension

Definition 137.2. The extension that represents the normal on a
single level may differ from the clock normal away from that level.
Only the derivative along the inclusion enters the second form.

See `st:classical-assembly:setting`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ, X)

namespace Space
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Space I g J t)


include h in
theorem extend_normal {s : J} (p : Leaf J t s) :
    ∃ (Z : ∀ q : M, TangentSpace I q) (Y : E → E) (D : Set E),
      VectorRepresentative I Z p.val p.val Y D ∧
        ∀ᶠ q in 𝓝 p, Z q.val = normal I g t q.val := by
  obtain ⟨Y,D,ho,hm,hs,he⟩ := h.normal_extension p (mem_extChartAt_source p.val)
  let Z := fun q : M => (chartD I p.val q).inverse (Y (extChartAt I p.val q))
  refine ⟨Z,Y,D,⟨ho,hm,hs,?_⟩,?_⟩
  · intro y hy
    obtain ⟨q,hq,rfl⟩ := (extChartAt I p.val).surjOn hy.1
    rw [vectorEntry_apply hq]
    exact ((chartD_invertible I hq).self_apply_inverse _).symm
  · filter_upwards [he, (h.slab.smooth s p).continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds' (mem_extChartAt_source (I := I) p.val))] with q heq hq
    unfold Z
    rw [← heq]
    exact (chartD_invertible I hq).inverse_apply_self _

omit [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem derivative_local {s : J} (p : Leaf J t s)
    {Z : ∀ q : M, TangentSpace I q} {Y : E → E} {D : Set E}
    (hZ : VectorRepresentative I Z p.val p.val Y D)
    (he : ∀ᶠ q in 𝓝 p, Z q.val = normal I g t q.val) (v : TangentSpace S p) :
    Hypersurface.derivativeAlong S I h.slab.metric.toSmoothMetric (inclusion J t s)
        (fun q => normal I g t q.val) p v =
      h.slab.metric.toSmoothMetric.vectorDerivative Z p.val (mfderiv S I (inclusion J t s) p v) := by
  have hj := (h.slab.smooth s).mdifferentiable (by simp) p
  have hc : (fun q : Leaf J t s => chartD I p.val q.val (Z q.val)) =ᶠ[𝓝 p]
      fun q => chartD I p.val q.val (normal I g t q.val) := by
    filter_upwards [he] with q hq using congrArg (chartD I p.val q.val) hq
  have hd := hc.mfderiv_eq (I := S) (I' := 𝓘(ℝ,E))
  have hx : Z p.val = normal I g t p.val := he.self_of_nhds
  refine Eq.trans ?_ (h.slab.metric.toSmoothMetric.derivativeAlong_local hj hZ v)
  dsimp only [Hypersurface.derivativeAlong]
  erw [hd, hx]
  rfl

end Space
end Curvature.Temporal
