import Curvature.ClassicalLapse.KineticBound.Point
import Curvature.Geometry.Constraints.Initial
import Curvature.Geometry.LapseEquation.Slice
import Curvature.Green.Laplacian.Hessian
import Curvature.ReferenceLapse.NormalEquation.Block

/-!
# Leaf operators read in a block

For `st:fd154-1:normal-equation`. A leaf metric and a symmetric form are represented near a point
by the slices of block coefficients. The intrinsic trace, length, divergence, Laplacian, Hessian
and Ricci tensor then have the block expressions at that point.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.ReferenceLapse.NormalEquation
open Atlas (coefficients coefficients_apply vectorCoords vectorCoords_apply differential
  coordinateBasis)
open Chart (Form Lin traceL traceL_eq_sum)
open Harmonic (X)
open NormalFoliation (slice space spaceL spatialD grad k shape mean normSq laplacian hessian
  spatialDivergence slice_derivative)
open Tensor (ofFormField evaluate metricPair)

local notation "I" => 𝓘(ℝ,X)
local notation "𝕖" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {G K : BilinearField I M} {χ : OpenPartialHomeomorph M X} {x : M} {t : ℝ}
    {U : Set (ℝ × X)} {n : ℝ × X → ℝ} {h : ℝ × X → Form X} {g : ℝ × X → Form (ℝ × X)}

/-- The vector with `G(K♯v,·) = K(v,·)`. -/
def sharp (G K : BilinearField I M) (x : M) (v : TangentSpace I x) : TangentSpace I x :=
  (G x).inverse (K x v)

/-- The metric and second form of a leaf are slices of block coefficients near a point. -/
structure Represents (n : ℝ × X → ℝ) (h : ℝ × X → Form X) (g : ℝ × X → Form (ℝ × X))
    (χ : OpenPartialHomeomorph M X) (t : ℝ) (G K : BilinearField I M) (x : M) : Prop where
  atlas : χ ∈ maximalAtlas I ∞ M
  source : x ∈ χ.source
  metric : slice h t =ᶠ[𝓝 (χ x)] coefficients χ G
  second : slice (k n g) t =ᶠ[𝓝 (χ x)] coefficients χ K

namespace Represents
variable (r : Represents n h g χ t G K x) (hG : IsRiemannian I G) (B : NormalFoliation.Block U n h g)
    (hz : (t,χ x) ∈ U)
include r

omit [IsManifold I ∞ M] in
/-- An orthonormal frame of the leaf gives one of the block metric. -/
theorem frame {e : Basis (Fin 3) ℝ (TangentSpace I x)}
    (he : Observer.OrthoFrame (G x).toBilinForm e) :
    Observer.OrthoFrame (h (t,χ x)).toBilinForm (e.map (differential r.atlas r.source).toLinearEquiv) := by
  intro i j
  have h₁ : h (t,χ x) = coefficients χ G (χ x) := r.metric.eq_of_nhds
  rw [ContinuousLinearMap.toBilinForm_apply,h₁,Basis.map_apply,Basis.map_apply]
  change coefficients χ G (χ x) (differential r.atlas r.source (e i))
    (differential r.atlas r.source (e j)) = _
  rw [coefficients_apply r.atlas r.source,ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  exact he i j

omit [IsManifold I ∞ M] in
theorem second_apply (u v : TangentSpace I x) :
    k n g (t,χ x) (differential r.atlas r.source u) (differential r.atlas r.source v) = K x u v := by
  have h₁ : k n g (t,χ x) = coefficients χ K (χ x) := r.second.eq_of_nhds
  rw [h₁,coefficients_apply r.atlas r.source,ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]

include B hz

omit [IsManifold I ∞ M] in
theorem symmetric (u v : TangentSpace I x) : K x u v = K x v u := by
  rw [← r.second_apply,← r.second_apply,B.k_symm hz]

include hG

theorem trace_eq : Initial.trace hG K x = mean h (k n g) (t,χ x) := by
  obtain ⟨e,he⟩ := DivCurl.frame_nonempty hG (by simp [X]) x
  have h₁ : Matrix.of (fun i j => hG.flat x (e i) (e j)) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact he i j
  rw [Initial.trace_components _ _ e,Initial.inverseGram,h₁,inv_one,
    B.mean_ortho hz _ (r.frame he)]
  simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq]
  exact Finset.sum_congr rfl fun i _ => (r.second_apply (e i) (e i)).symm

theorem normSq_eq : Initial.normSq hG K x = normSq h (k n g) (t,χ x) := by
  obtain ⟨e,he⟩ := DivCurl.frame_nonempty hG (by simp [X]) x
  have h₁ : Matrix.of (fun i j => hG.flat x (e i) (e j)) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact he i j
  rw [Initial.normSq_components _ _ e,Initial.inverseGram,h₁,inv_one,
    B.normSq_ortho hz _ (r.frame he)]
  simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq,
    Finset.sum_ite_irrel,Finset.sum_const_zero,sq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg₂ (· * ·) (r.second_apply (e i) (e j)).symm (r.second_apply (e i) (e j)).symm

/-- The full contraction of the second form with a form read in the chart. -/
theorem pair_eq {T : Tensor (TangentSpace I x) 0 2} {A : Form X}
    (hA : ∀ u v, evaluate Fin.elim0 ![u,v] T =
      A (differential r.atlas r.source u) (differential r.atlas r.source v)) :
    metricPair (hG.flat x) 0 2 (ofFormField K x) T =
      traceL ((shape h (k n g) (t,χ x)).comp ((h (t,χ x)).inverse.comp A)) := by
  obtain ⟨e⟩ := DivCurl.frame_nonempty hG (by simp [X]) x
  let c := e.val.map (differential r.atlas r.source).toLinearEquiv
  have hc : Observer.OrthoFrame (h (t,χ x)).toBilinForm c := r.frame e.property
  have hc' (i : Fin 3) : c i = differential r.atlas r.source (e.val i) := rfl
  have hi := (B.spatial_invertible hz).self_apply_inverse
  rw [ClassicalLapse.Kinetic.pair_formula hG K e,traceL_eq_sum _ c]
  have hs (i : Fin 3) : c.repr ((shape h (k n g) (t,χ x)) ((h (t,χ x)).inverse (A (c i)))) i =
      ∑ j, A (c i) (c j) * k n g (t,χ x) (c i) (c j) := by
    rw [← hc.coord,ContinuousLinearMap.toBilinForm_apply,B.shape_lower hz,B.k_symm hz]
    conv_lhs => rw [← c.sum_repr ((h (t,χ x)).inverse (A (c i)))]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,smul_eq_mul,← hc.coord,ContinuousLinearMap.toBilinForm_apply,hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (hs i).symm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hA,hc',hc',r.second_apply,mul_comm]

/-- Divergence of a vector field whose coordinates are a smooth slice. -/
theorem divergence_eq {V : ∀ p : M, TangentSpace I p} {Y : ℝ × X → X} (hY : ContDiffOn ℝ ∞ Y U)
    (he : slice Y t =ᶠ[𝓝 (χ x)] vectorCoords χ V) :
    hG.divergence V x = spatialDivergence (𝕖).toBasis h Y (t,χ x) := by
  have hd := B.differentiable hz hY
  have hc : ContDiffAt ℝ 1 (vectorCoords χ V) (χ x) := by
    have h₁ : ContDiffAt ℝ 1 (slice Y t) (χ x) :=
      ((hY.contDiffAt (B.isOpen.mem_nhds hz)).of_le (by simp)).comp (χ x)
        (contDiffAt_const.prodMk contDiffAt_id)
    exact h₁.congr_of_eventuallyEq he.symm
  have hV := ((Atlas.vectorCoords_regularAt_iff r.atlas r.source (by
    exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).mp hc).mdifferentiableAt (by simp)
  have hΓ : Chart.christoffel (coefficients χ G) (χ x) = NormalFoliation.sliceGamma h (t,χ x) := by
    unfold NormalFoliation.sliceGamma Chart.christoffel
    rw [← r.metric.eq_of_nhds,← r.metric.fderiv_eq]
  rw [hG.toSmoothMetric.divergence_inChart r.atlas r.source hV,B.divergence_eq hz 𝕖 hd,
    ← he.fderiv_eq,← he.eq_of_nhds,hΓ]
  exact congrArg (fun L => traceL (L + _)) (slice_derivative (z := (t,χ x)) hd)

omit B hz

theorem gradient_eq (B : NormalFoliation.Block U n h g) (hz : (t,χ x) ∈ U) {f : M → ℝ} {F : ℝ × X → ℝ}
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (hF : ContDiffOn ℝ ∞ F U)
    (he : slice F t =ᶠ[𝓝 (χ x)] f ∘ χ.symm) :
    slice (grad h F) t =ᶠ[𝓝 (χ x)] vectorCoords χ (gradient I G f) := by
  have hm : ∀ᶠ y in 𝓝 (χ x), (t,y) ∈ U :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (B.isOpen.mem_nhds hz)
  filter_upwards [χ.open_target.mem_nhds (χ.map_source r.source),hm,r.metric,
    he.eventually_nhds] with y hy hu hg hn
  obtain ⟨q,hq,rfl⟩ := χ.surjOn hy
  rw [Harmonic.gradient_coords hG.toSmoothMetric r.atlas hq (hf.mdifferentiable (by simp) q),
    ← EventuallyEq.fderiv_eq hn,slice_derivative (z := (t,χ q)) (B.differentiable hu hF),← hg]
  rfl

theorem laplacian_eq (B : NormalFoliation.Block U n h g) (hz : (t,χ x) ∈ U) {f : M → ℝ} {F : ℝ × X → ℝ}
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (hF : ContDiffOn ℝ ∞ F U)
    (he : slice F t =ᶠ[𝓝 (χ x)] f ∘ χ.symm) :
    Harmonic.laplacian hG f x = laplacian h F (t,χ x) := by
  rw [Harmonic.laplacian,B.laplacian_divergence hF hz 𝕖]
  exact r.divergence_eq hG B hz (B.grad_smooth hF) (r.gradient_eq hG B hz hf hF he)

theorem hessian_eq (B : NormalFoliation.Block U n h g) (hz : (t,χ x) ∈ U) {f : M → ℝ} {F : ℝ × X → ℝ}
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (hF : ContDiffOn ℝ ∞ F U)
    (he : slice F t =ᶠ[𝓝 (χ x)] f ∘ χ.symm) (u v : TangentSpace I x) :
    evaluate Fin.elim0 ![u,v] (Tensor.hessian Initial.basis hG.toSmoothMetric f x) =
      hessian h F (t,χ x) (differential r.atlas r.source u) (differential r.atlas r.source v) := by
  have hf₂ : ContMDiffOn I 𝓘(ℝ,ℝ) 2 f univ :=
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contMDiffOn
  have hl := Green.lowered_derivative_chart hG.toSmoothMetric r.atlas r.source isOpen_univ hf₂
    (mem_univ x) (differential r.atlas r.source u) (differential r.atlas r.source v)
  rw [coefficients_apply r.atlas r.source,ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply] at hl
  letI := tangent_finite I x
  rw [Green.hessian_tensor hG.toSmoothMetric Initial.basis isOpen_univ hf₂ (mem_univ x),
    ofFormField,Tensor.ofBilinear_apply]
  refine Eq.trans hl ?_
  rw [NormalFoliation.hessian_eq_slice (h := h) B.isOpen hF hz]
  change _ = Chart.scalarHessian (slice h t) (slice F t) (χ x) _ _
  have h₁ : Chart.christoffel (slice h t) (χ x) = Chart.christoffel (coefficients χ G) (χ x) := by
    unfold Chart.christoffel
    rw [r.metric.eq_of_nhds,r.metric.fderiv_eq]
  have h₂ := he.fderiv (𝕜 := ℝ)
  rw [Chart.scalarHessian,Chart.scalarHessian,Chart.oneFormD_apply,Chart.oneFormD_apply,h₁,
    h₂.fderiv_eq,h₂.eq_of_nhds]

omit hG

theorem ricci_eq (hG : SmoothMetric I G) (u v : TangentSpace I x) :
    hG.ricciValue x u v = Chart.ricci (slice h t) (χ x)
      (differential r.atlas r.source u) (differential r.atlas r.source v) := by
  rw [(Hypersurface.traces_inChart hG r.atlas r.source).1 u v]
  have hc : Chart.christoffel (coefficients χ G) =ᶠ[𝓝 (χ x)] Chart.christoffel (slice h t) := by
    filter_upwards [eventually_eventually_nhds.mpr r.metric] with y hy
    change slice h t =ᶠ[𝓝 y] coefficients χ G at hy
    rw [Chart.christoffel,Chart.christoffel,hy.eq_of_nhds,hy.fderiv_eq]
  rw [Chart.ricci,Chart.ricci,Chart.ricciEnd,Chart.ricciEnd,Chart.curvatureOp,Chart.curvatureOp,
    hc.eq_of_nhds,hc.fderiv_eq]

end Represents
end Curvature.ReferenceLapse.NormalEquation
