import Curvature.Geometry.NormalLapse.Traces
import Curvature.Harmonic.Laplacian

/-!
# The lapse gradient and Laplacian on actual slices

For `st:a30-smooth-trace:normal-lapse`, the gradient uses the differential
of the restricted lapse. The trace of its covariant derivative computes
the intrinsic Laplacian on the label manifold with its induced metric.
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

namespace Patch

variable (C : Patch I g J t X χ)

include P in
theorem gradient_eq (hχ : χ ∈ maximalAtlas S ∞ N)
    (hs : s ∈ J.carrier) (hx : x ∈ χ.source) (hw : (s,χ x) ∈ C.W) :
    NormalFoliation.grad C.h C.n (s,χ x) =
      vectorCoords χ (gradient S (Product.G I g X s) (Product.n I g t X s)) (χ x) := by
  rw [Harmonic.gradient_coords (P.slice_metric hs).toSmoothMetric hχ hx
    ((P.lapse_smooth hs).mdifferentiable (by simp) x),
    ← (C.lapse_near hs hx hw).fderiv_eq,NormalFoliation.slice_derivative (C.block.dn hw),
    NormalFoliation.grad,C.spatial _ hs _ hx hw]
  rfl

theorem laplacian_eq (hχ : χ ∈ maximalAtlas S ∞ N)
    (hs : s ∈ J.carrier) (hx : x ∈ χ.source) (hw : (s,χ x) ∈ C.W) :
    NormalFoliation.laplacian C.h C.n (s,χ x) =
      Harmonic.laplacian (P.slice_metric hs) (Product.n I g t X s) x := by
  let G : BilinearField S N := Product.G I g X s
  let f := Product.n I g t X s
  have he : NormalFoliation.slice (NormalFoliation.grad C.h C.n) s =ᶠ[𝓝 (χ x)]
      vectorCoords χ (gradient S G f) := by
    filter_upwards [χ.open_target.mem_nhds (χ.map_source hx),
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (C.block.isOpen.mem_nhds hw)] with y hy hu
    obtain ⟨q,hq,rfl⟩ := χ.surjOn hy
    exact C.gradient_eq P hχ hs hq hu
  have hc := C.coefficients_near hs hx hw
  have hΓ : christoffel (coefficients χ G) (χ x) = NormalFoliation.sliceGamma C.h (s,χ x) := by
    unfold NormalFoliation.sliceGamma christoffel G
    rw [← hc.eq_of_nhds,← hc.fderiv_eq]
  have hv := ((Harmonic.gradient_regular (P.slice_metric hs).toSmoothMetric isOpen_univ
    ((P.lapse_smooth hs).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contMDiffOn)
    |>.contMDiffAt (univ_mem (f := 𝓝 x))).mdifferentiableAt (by simp)
  have hd := ((C.block.grad_smooth C.block.lapse).contDiffAt
    (C.block.isOpen.mem_nhds hw)).differentiableAt (by simp)
  rw [Harmonic.laplacian,(P.slice_metric hs).toSmoothMetric.divergence_inChart hχ hx hv,
    ← he.fderiv_eq,NormalFoliation.slice_derivative hd,← he.eq_of_nhds,hΓ,NormalFoliation.laplacian]
  apply congrArg traceL
  apply ContinuousLinearMap.ext
  intro u
  apply (C.block.spatial_invertible hw).injective
  rw [ContinuousLinearMap.comp_apply,(C.block.spatial_invertible hw).self_apply_inverse]
  apply ContinuousLinearMap.ext
  intro v
  have hsym := (C.block.slice_metric s).christoffel_symm (x := χ x) hw
    (NormalFoliation.grad C.h C.n (s,χ x)) u
  change _ = C.h (s,χ x) (_ + christoffel (NormalFoliation.slice C.h s) (χ x)
    (NormalFoliation.grad C.h C.n (s,χ x)) u) v
  rw [hsym]
  exact (C.block.grad_derivative hw u v).symm

end Patch

namespace Product

/-- Covariant differentiation of the ambient normal along the product
curve of velocity nT. The right side lies in the actual tangent space
of the spacetime, by the differential of the leaf map. -/
theorem acceleration (hs : s ∈ J.carrier) (x : N) :
    P.metric.toSmoothMetric.vectorDerivative (normal I g t) (X (s,x))
      (normalVelocity I g t (X (s,x))) =
        mfderiv S I (leaf X s) x (gradient S (G I g X s) (n I g t X s) x) := by
  let χ := chartAt L x
  have hc := chart_mem_maximalAtlas (I := S) (n := ∞) x
  have hx : x ∈ χ.source := mem_chart_source _ _
  obtain ⟨C,hw⟩ := P.patch hc hs hx
  have hm := C.metric s hs x hx hw
  have hd := C.normal_deriv P hs hx hw _ _ (C.R.time_deriv P hs hx (C.sub hw))
  rw [C.block.time_normal hw,C.gradient_eq P hc hs hx hw,vectorCoords_apply hc hx,
    C.R.space_deriv P hc hs hx (C.sub hw),ContinuousLinearEquiv.symm_apply_apply] at hd
  exact (chartD_invertible I hm.source).injective hd.symm

theorem lapse_equation (hV : P.metric.toSmoothMetric.Vacuum) (hH : P.Maximal)
    (hs : s ∈ J.carrier) (x : N) :
    Harmonic.laplacian (P.slice_metric hs) (n I g t X s) x =
      Initial.normSq (P.slice_metric hs) (P.second s) x * n I g t X s x := by
  have hc := chart_mem_maximalAtlas (I := S) (n := ∞) x
  have hx := mem_chart_source L x
  obtain ⟨C,hw⟩ := P.patch hc hs hx
  exact (C.laplacian_eq P hc hs hx hw).symm.trans (C.lapse_equation P hV hH hc hs hx hw)

end Product
end Curvature.NormalLapse
