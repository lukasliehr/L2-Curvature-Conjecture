import Curvature.Geometry.LapseEquation.Leaf
import Curvature.Geometry.Bochner.Derivative

/-!
# Lapse and Ricci on the product manifold

For `sc:geometry:lapse` the slice metric in the vacuum evolution
is the actual Riemannian metric on the leaf. The coordinate equations
are valid in every product chart, and an intrinsically maximal vacuum
foliation satisfies the scalar lapse equation in every spatial chart.
-/

open Filter Module Set Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.NormalFoliation.Data
open Atlas Chart

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} (d : Data (E := E) I M) {χ : OpenPartialHomeomorph M E}
    {x : M}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)

theorem spatialRicci_inChart (hχ : χ ∈ maximalAtlas S ∞ M)
    (s : I) (hx : x ∈ χ.source) (u v : TangentSpace S x) :
    (d.riemannian s s.property).ricciValue x u v =
      ricci (slice (d.spatialIn χ) s) (χ x) (differential hχ hx u) (differential hχ hx v) :=
  (Hypersurface.traces_inChart (d.riemannian s s.property).toSmoothMetric hχ hx).1 u v

theorem ricci_inChart (t : I) (hχ : χ ∈ maximalAtlas S ∞ M)
    {q : I × M} (hq : q ∈ (box t χ).source) (u v : TangentSpace A q) :
    d.smooth.ricciValue q u v = ricci (coefficients (box t χ) d.metric) (box t χ q)
      (differential (box_atlas t hχ) hq u) (differential (box_atlas t hχ) hq v) :=
  (Hypersurface.traces_inChart d.smooth (box_atlas t hχ) hq).1 u v

theorem vacuum_inChart (t : I) (hχ : χ ∈ maximalAtlas S ∞ M)
    {q : I × M} (hq : q ∈ (box t χ).source) (hv : d.smooth.ricciJet 0 q = 0) :
    ricci (coefficients (box t χ) d.metric) (box t χ q) = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := (differential (box_atlas t hχ) hq).surjective u
  obtain ⟨v,rfl⟩ := (differential (box_atlas t hχ) hq).surjective v
  rw [← d.ricci_inChart t hχ hq,SmoothMetric.ricciValue,hv]
  rfl

theorem H_coords (t : I) (hχ : χ ∈ maximalAtlas S ∞ M) :
    EqOn (d.H ∘ (box t χ).symm)
      (mean (d.spatialIn χ) (k (d.lapseIn χ) (coefficients (box t χ) d.metric)))
      (box t χ).target := by
  intro z hz
  obtain ⟨q,hq,rfl⟩ := (box t χ).surjOn hz
  rw [Function.comp_apply,(box t χ).left_inv hq]
  exact d.H_inChart t hχ q.1 hq.2

theorem H_smooth : ContMDiff A 𝓘(ℝ,ℝ) ∞ d.H := by
  intro q
  let χ := chartAt E q.2
  have hχ := chart_mem_maximalAtlas (I := S) (n := ∞) q.2
  have hp : q ∈ (box q.1 χ).source := mem_chart_source (ℝ × E) q
  have hc : ContDiffOn ℝ ∞ (d.H ∘ (box q.1 χ).symm) (box q.1 χ).target := by
    apply ContDiffOn.congr _ (d.H_coords q.1 hχ)
    rw [box_target]
    exact (d.block q.1 hχ).mean_smooth
  have hd := hc.contDiffAt ((box q.1 χ).open_target.mem_nhds ((box q.1 χ).map_source hp))
  apply (hd.contMDiffAt.comp q (contMDiffAt_of_mem_maximalAtlas
    (box_atlas q.1 hχ) hp)).congr_of_eventuallyEq
  filter_upwards [(box q.1 χ).open_source.eventually_mem hp] with p hp'
  rw [Function.comp_apply,Function.comp_apply,(box q.1 χ).left_inv hp']

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem lapse_chart (s : I) (hx : x ∈ χ.source) :
    d.lapseIn χ (s,χ x) = d.lapseValue (s,x) := by
  simp only [lapseIn,lapseValue,χ.left_inv hx]

theorem lapse_hessian (hχ : χ ∈ maximalAtlas S ∞ M) (s : I) (hx : x ∈ χ.source) :
    hessian (d.spatialIn χ) (d.lapseIn χ) (s,χ x) =
      scalarHessian (coefficients χ (d.h s)) (slice (d.lapseIn χ) s) (χ x) :=
  hessian_eq_slice (z := ((s:ℝ),χ x)) (h := d.spatialIn χ)
    (d.block s hχ).isOpen (d.block s hχ).lapse ⟨s.property,χ.map_source hx⟩

theorem lapse_laplacian (hχ : χ ∈ maximalAtlas S ∞ M) (s : I) (hx : x ∈ χ.source) :
    laplacian (d.spatialIn χ) (d.lapseIn χ) (s,χ x) =
      scalarLaplace (coefficients χ (d.h s)) (slice (d.lapseIn χ) s) (χ x) := by
  rw [laplacian,d.lapse_hessian hχ s hx]
  rfl

theorem mean_evolution (hχ : χ ∈ maximalAtlas S ∞ M) (s : I) (hx : x ∈ χ.source) :
    fderiv ℝ (d.H ∘ (box s χ).symm) (s,χ x) (time E) =
      -scalarLaplace (coefficients χ (d.h s)) (slice (d.lapseIn χ) s) (χ x) +
        d.lapseValue (s,x) * d.kSquared (s,x) +
        d.lapseValue (s,x) * d.smooth.ricciValue (s,x) (d.T (s,x)) (d.T (s,x)) := by
  have hp : (s,x) ∈ (box s χ).source := ⟨by rw [time_source]; trivial,hx⟩
  have hz : ((s:ℝ),χ x) ∈ (I : Set ℝ) ×ˢ χ.target := ⟨s.property,χ.map_source hx⟩
  have he := (d.H_coords s hχ).eventuallyEq_of_mem
    ((box s χ).open_target.mem_nhds ((box s χ).map_source hp))
  change fderiv ℝ _ (box s χ (s,x)) _ = _
  rw [he.fderiv_eq,d.ricci_inChart s hχ hp,d.T_coordinates s hχ hp,box_apply]
  rw [(d.block s hχ).mean_evolution hz,d.lapse_laplacian hχ s hx,
    d.lapse_chart s hx,d.kSquared_inChart s hχ s hx]

theorem maximal_lapse (hv : d.smooth.VacuumOn univ) (hH : ∀ q, d.H q = 0)
    (hχ : χ ∈ maximalAtlas S ∞ M) (s : I) (hx : x ∈ χ.source) :
    scalarLaplace (coefficients χ (d.h s)) (slice (d.lapseIn χ) s) (χ x) =
      d.lapseValue (s,x) * d.kSquared (s,x) := by
  have he := d.mean_evolution hχ s hx
  have h₀ : d.H ∘ (box s χ).symm = fun _ => 0 := funext fun _ => hH _
  rw [h₀,fderiv_const_apply,zero_apply,SmoothMetric.ricciValue,hv _ (mem_univ _)] at he
  change 0 = -_ + _ + _ * (0 : ℝ) at he
  linarith only [he]

end Curvature.NormalFoliation.Data
