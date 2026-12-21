import Curvature.Registration.HitTangency.Trace
import Curvature.Registration.SegmentJet.Basic

/-!
# Maximal graph equation in a common parametrization

For `st:P0-match:causal:local`, a smooth local isometry from a
coordinate domain to the spacetime identifies its graph with the
original full level. The spatial parameter map is obtained by reading
off the original normal labels. This also applies after composing
the parametrization with the open isometry of a hit.
-/

open Filter Module Set IsManifold Manifold
open scoped Matrix.Norms.Frobenius ContDiff Topology Manifold

noncomputable section

namespace Curvature.Registration.HitTangency

open Harmonic (X)
open Temporal (Leaf)
open Graph (MetricField directE directH directEquation)

local notation "Y" => Einstein.X
local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,Y)
local notation "R" => (𝓡∂ 4)

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace 4) M] [ChartedSpace (EuclideanHalfSpace 4) M']
    [IsManifold R ∞ M] [IsManifold R ∞ M']
    {g : BilinearField R M} {g' : BilinearField R M'}
    {G : MetricField} {O : Set Y} {Z : Y → M}

/-- The model metric evaluated on full ambient tangent vectors. -/
structure MetricMap (G : MetricField) (O : Set Y) (g : BilinearField R M) (Z : Y → M) : Prop where
  model : Chart.IsMetricOn G O
  smooth : ContMDiffOn A R ∞ Z O
  metric : ∀ y ∈ O, ∀ v w : Y,
    G y v w = g (Z y) (mfderiv A R Z y v) (mfderiv A R Z y w)

theorem chart_deriv {a : M} {y : Y} (hZ : MDifferentiableAt A R Z y)
    (hy : Z y ∈ (extChartAt R a).source) (v : Y) :
    fderiv ℝ (extChartAt R a ∘ Z) y v =
      chartD R a (Z y) (mfderiv A R Z y v) := by
  have he : MDifferentiableAt R A (extChartAt R a) (Z y) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source R])
  rw [← mfderiv_eq_fderiv,mfderiv_comp _ he hZ]
  rfl

namespace MetricMap

variable (P : MetricMap G O g Z)
include P

omit [IsManifold R ∞ M] in
theorem restrict {W : Set Y} (hw : IsOpen W) (hs : W ⊆ O) : MetricMap G W g Z :=
  ⟨P.model.mono hw hs,P.smooth.mono hs,fun y hy => P.metric y (hs hy)⟩

omit [IsManifold R ∞ M] [IsManifold R ∞ M'] in
theorem compose {V : Set M} {e : M → M'} (he : IsometryOn R R g g' V e)
    (hm : MapsTo Z O V) : MetricMap G O g' (e ∘ Z) := by
  refine ⟨P.model,he.smooth.comp P.smooth hm,fun y hy v w => ?_⟩
  have hd := (P.smooth.contMDiffAt (P.model.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
  rw [P.metric y hy,he.metric _ (hm hy),mfderiv_comp y (he.differentiable (hm hy)) hd]
  rfl

theorem coordinates {y : Y} (hy : y ∈ O) (a : M) {B : MetricField} {V : Set Y}
    (hB : MetricRepresentative R g a (Z y) B V) :
    ∃ U, y ∈ U ∧ Chart.MetricPullbackOn (extChartAt R a ∘ Z) G B U U V := by
  let L := O ∩ Z ⁻¹' (extChartAt R a).source
  have ho : IsOpen L := P.smooth.continuousOn.isOpen_inter_preimage
    P.model.isOpen (isOpen_extChartAt_source _)
  have hc : ContMDiffOn R A ∞ (extChartAt R a) (extChartAt R a).source := by
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have hs : ContDiffOn ℝ ∞ (extChartAt R a ∘ Z) L := contMDiffOn_iff_contDiffOn.mp
    (hc.comp (P.smooth.mono inter_subset_left) inter_subset_right)
  let U := L ∩ (extChartAt R a ∘ Z) ⁻¹' V
  have hu : IsOpen U := hs.continuousOn.isOpen_inter_preimage ho hB.metric.isOpen
  refine ⟨U,⟨⟨hy,hB.source⟩,hB.mem⟩,P.model.mono hu (fun _ hx => hx.1.1),
    hB.metric,hs.mono inter_subset_left,hu.uniqueDiffOn,Subset.rfl,inter_subset_right,rfl,?_⟩
  intro u hu v w
  have hd := (P.smooth.contMDiffAt (P.model.isOpen.mem_nhds hu.1.1)).mdifferentiableAt (by simp)
  rw [P.metric _ hu.1.1,chart_deriv hd hu.1.2,chart_deriv hd hu.1.2]
  exact (hB.eval hu.1.2 hu.2 _ _).symm

variable [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D R J g t ι F) {f : X → ℝ} {x : X}

theorem graph_equation (hd : d.Smooth) (s : J)
    (hf : ∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ f u) (hx : graph f x ∈ O)
    (he : ∀ᶠ u in 𝓝 x, t (Z (graph f u)) = s.val) :
    (directH G x (f x) (fderiv ℝ f x)).PosDef ∧ directEquation G f x := by
  let ψ := d.product.map s ∘ d.product.label ∘ Z ∘ graph f
  let j := Temporal.inclusion J.toDomain t s
  have hj : j ∘ ψ =ᶠ[𝓝 x] Z ∘ graph f := by
    filter_upwards [he] with y hy
    let p : Leaf J.toDomain t s := ⟨Z (graph f y),hy⟩
    exact congrArg Subtype.val (d.product.map_label s p)
  have hψ : ∀ᶠ y in 𝓝 x, MDifferentiableAt S S ψ y := by
    have hl := ((d.smooth_product hd).2.2.2.1 d.product).2
    filter_upwards [hf,(graph_smooth hf.self_of_nhds).continuousAt.eventually
      (P.model.isOpen.eventually_mem hx)] with y hy hm
    exact (((d.product.map_smooth d.space s).comp hl).mdifferentiable (by simp) _).comp y
      (((P.smooth.contMDiffAt (P.model.isOpen.mem_nhds hm)).mdifferentiableAt (by simp)).comp y
        ((graph_smooth hy).contMDiffAt.mdifferentiableAt (by simp)))
  let a := Z (graph f x)
  obtain ⟨B,V,hB⟩ := d.space.slab.metric.toSmoothMetric.local_extension a a (mem_extChartAt_source _)
  obtain ⟨U,hu,hp⟩ := P.coordinates hx a hB
  have hm : MetricRepresentative R g a (j (ψ x)) B V := by
    rw [show j (ψ x) = a from hj.eq_of_nhds]
    exact hB
  let C : Surface (d.space.spacelike s) G f x :=
    ⟨ψ,a,B,V,_,U,hu,hp,hm,hψ,hf,hj.fun_comp (extChartAt R a)⟩
  exact ⟨C.positive,C.equation (d.maximal _ _)⟩

end MetricMap
end Curvature.Registration.HitTangency
