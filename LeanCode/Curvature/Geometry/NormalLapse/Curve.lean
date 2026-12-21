import Curvature.Geometry.NormalLapse.Gradient

/-!
# Covariant acceleration along the product curves

For `st:a30-smooth-trace:normal-lapse`, express the derivative of the
actual normal components in any ambient chart. Adding the Christoffel
term gives the image of the slice gradient. Included faces use a right
or left derivative, respectively.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.NormalLapse
open Atlas Chart
open NormalFoliation (time space)

local notation "L" => Harmonic.X
local notation "S" => 𝓘(ℝ,Harmonic.X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace Harmonic.X N] [FiniteDimensional ℝ E]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {X : ℝ × N → M} {χ : OpenPartialHomeomorph N L}
    {s : ℝ} {x : N} [IsManifold I ∞ M] [IsManifold 𝓘(ℝ,Harmonic.X) ∞ N]
    (P : Product (V := Harmonic.X) I g J t X)

namespace Product

variable {a : M} {A : E → Form E} {U : Set E}

/-- Components of the ambient normal along the product map at fixed label. -/
def normalCurve (I : ModelWithCorners ℝ E H) (g : BilinearField I M)
    (t : M → ℝ) (X : ℝ × N → M) (a : M) (x : N) (r : ℝ) :=
  chartD I a (X (r,x)) (normal I g t (X (r,x)))

/-- The expected coordinate derivative after moving the connection term
to the other side. -/
def normalRate (I : ModelWithCorners ℝ E H) (g : BilinearField I M)
    (t : M → ℝ) (X : ℝ × N → M) (a : M) (A : E → Form E) (x : N) (s : ℝ) :=
  chartD I a (X (s,x)) (mfderiv S I (leaf X s) x
    (gradient S (G I g X s) (n I g t X s) x)) -
    christoffel A (extChartAt I a (X (s,x)))
      (chartD I a (X (s,x)) (normalVelocity I g t (X (s,x))))
      (normalCurve I g t X a x s)

include P

theorem normal_derivative (hs : s ∈ J.carrier) (hA : MetricRepresentative I g a (X (s,x)) A U) :
    HasDerivWithinAt (normalCurve I g t X a x) (normalRate I g t X a A x s) J.carrier s := by
  let c := fun r => X (r,x)
  have hc : ContinuousOn c J.carrier :=
    continuousOn_iff_continuous_restrict.mpr
      (P.embedding.continuous.comp (continuous_id.prodMk continuous_const))
  have hT := P.metric.toSmoothMetric.smooth_normal P.clock P.timelike
  obtain ⟨Y,D,hY⟩ := hT _ _ hA.source
  have he := P.metric.toSmoothMetric.vectorDerivative_eval P.atlas hT hA hY
    (normalVelocity I g t (X (s,x)))
  rw [P.acceleration hs x,hY.eval hA.source hY.mem] at he
  have hd := P.velocity _ hs x a hA.source
  have hv := ((hY.smooth.contDiffAt (hY.isOpen.mem_nhds hY.mem)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivWithinAt s hd
  rw [normalRate,he,normalCurve,add_sub_cancel_right]
  refine hv.congr_of_eventuallyEq_of_mem ?_ hs
  filter_upwards [(hc s hs).preimage_mem_nhdsWithin (extChartAt_source_mem_nhds' hA.source),
    hd.continuousWithinAt.preimage_mem_nhdsWithin (hY.isOpen.mem_nhds hY.mem)] with r hr hD
  exact (hY.eval hr hD).symm

theorem normal_interior (hs : s ∈ interior J.carrier)
    (hA : MetricRepresentative I g a (X (s,x)) A U) :
    HasDerivAt (normalCurve I g t X a x) (normalRate I g t X a A x s) s :=
  (P.normal_derivative (interior_subset hs) hA).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)

theorem normal_lower {r : J} (hr : r ∈ J.lowerEnd)
    (hA : MetricRepresentative I g a (X (r,x)) A U) :
    HasDerivWithinAt (normalCurve I g t X a x) (normalRate I g t X a A x r) (Ici r.val) r.val :=
  (P.normal_derivative r.property hA).mono_of_mem_nhdsWithin
    (by rw [← J.nhdsWithin_lower hr]; exact self_mem_nhdsWithin)

theorem normal_upper {r : J} (hr : r ∈ J.upperEnd)
    (hA : MetricRepresentative I g a (X (r,x)) A U) :
    HasDerivWithinAt (normalCurve I g t X a x) (normalRate I g t X a A x r) (Iic r.val) r.val :=
  (P.normal_derivative r.property hA).mono_of_mem_nhdsWithin
    (by rw [← J.nhdsWithin_upper hr]; exact self_mem_nhdsWithin)

end Product
end Curvature.NormalLapse
