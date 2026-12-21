import Curvature.Einstein.Cap.Match
import Curvature.Geometry.TimeCut.Composition

/-!
# Lifting a comparison in extended charts

Use ambient extensions only to compute derivatives. The source of a
lift is relatively open in the original manifold. Composition of the
given chart transitions gives the extension property in arbitrary charts.

See `st:einstein-b:cap-matching:same-side`.
-/

open Filter Module Set Metric IsManifold Manifold
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Cap

open Sobolev (axis)
open Registration (IsometryOn)
local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,Space)


namespace Local

/-- A comparison in two chosen ambient charts. -/
structure Transfer {M P : Type*} [TopologicalSpace M] [ChartedSpace Half M]
    [TopologicalSpace P] [ChartedSpace Half P]
    (p : M) (q : P) (e : OpenPartialHomeomorph X X) : Prop where
  smooth : ContDiffOn ℝ ∞ e e.source
  maps : ∀ x ∈ e.source, x ∈ (extChartAt R p).target → e x ∈ (extChartAt R q).target

namespace Transfer

variable {M P : Type*} [TopologicalSpace M] [ChartedSpace Half M]
    [TopologicalSpace P] [ChartedSpace Half P] {p : M} {q : P}
    {e : OpenPartialHomeomorph X X} (h : Transfer p q e)

def source (p : M) (e : OpenPartialHomeomorph X X) : Set M :=
  (extChartAt R p).source ∩ extChartAt R p ⁻¹' e.source

def lift (p : M) (q : P) (e : OpenPartialHomeomorph X X) (x : M) : P :=
  (extChartAt R q).symm (e (extChartAt R p x))

theorem open_source (p : M) (e : OpenPartialHomeomorph X X) : IsOpen (source p e) :=
  (continuousOn_extChartAt _).isOpen_inter_preimage (isOpen_extChartAt_source _) e.open_source

include h

theorem mapsTo (x : M) (hx : x ∈ source p e) :
    lift p q e x ∈ (extChartAt R q).source :=
  (extChartAt R q).map_target (h.maps _ hx.2 ((extChartAt R p).map_source hx.1))

theorem coordinate (x : M) (hx : x ∈ source p e) :
    extChartAt R q (lift p q e x) = e (extChartAt R p x) :=
  (extChartAt R q).right_inv (h.maps _ hx.2 ((extChartAt R p).map_source hx.1))

theorem image : MapsTo (lift p q e) (source p e) (source q e.symm) := by
  intro x hx
  refine ⟨h.mapsTo _ hx,?_⟩
  rw [mem_preimage,h.coordinate x hx]
  exact e.map_source hx.2

theorem left_inv (x : M) (hx : x ∈ source p e) :
    lift q p e.symm (lift p q e x) = x := by
  rw [lift,h.coordinate x hx,e.left_inv hx.2,(extChartAt R p).left_inv hx.1]

theorem continuous : ContinuousOn (lift p q e) (source p e) :=
  (continuousOn_extChartAt_symm _).comp
    (e.continuousOn.comp ((continuousOn_extChartAt _).mono inter_subset_left) inter_subset_right)
    (fun _ hx => h.maps _ hx.2 ((extChartAt R p).map_source hx.1))

def homeo (h' : Transfer q p e.symm) : OpenPartialHomeomorph M P where
  toFun := lift p q e
  invFun := lift q p e.symm
  source := source p e
  target := source q e.symm
  map_source' _ hx := h.image hx
  map_target' _ hx := h'.image hx
  left_inv' := h.left_inv
  right_inv' := h'.left_inv
  open_source := open_source _ _
  open_target := open_source _ _
  continuousOn_toFun := h.continuous
  continuousOn_invFun := h'.continuous

theorem representative {x : M} (hx : x ∈ source p e) :
    ChartRepresentative R R (lift p q e) p q x e e.source :=
  ⟨e.open_source,hx.2,h.smooth,fun y hy hw => h.mapsTo y ⟨hy,hw⟩,
    fun y hy hw => (h.coordinate y ⟨hy,hw⟩).symm⟩

theorem extensions (ha : HasChartExtensions R R (id : M → M))
    (hb : HasChartExtensions R R (id : P → P)) (x : M) (hx : x ∈ source p e)
    (a : M) (b : P) (hx' : x ∈ (extChartAt R a).source)
    (hy' : lift p q e x ∈ (extChartAt R b).source) :
    ∃ φ W, ChartRepresentative R R (lift p q e) a b x φ W := by
  obtain ⟨f,U,hf⟩ := ha x a p hx' hx.1
  obtain ⟨g,V,hg⟩ := hb _ q b (h.mapsTo x hx) hy'
  have hr := hg.comp (h.representative hx) hx.1
  have he := ChartRepresentative.comp (f := id) (g := id ∘ lift p q e) hr hf hx'
  exact ⟨_,_,he⟩

variable [IsManifold R ∞ M] [IsManifold R ∞ P]

theorem regular : ContMDiffOn R R ∞ (lift p q e) (source p e) := by
  have hc : ContMDiffOn R 𝓘(ℝ,X) ∞ (extChartAt R p) (extChartAt R p).source := by
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have hd : ContMDiffOn 𝓘(ℝ,X) R ∞ (extChartAt R q).symm (extChartAt R q).target :=
    contMDiffOn_extChartAt_symm _
  exact hd.comp (h.smooth.contMDiffOn.comp (hc.mono inter_subset_left) inter_subset_right)
    (fun _ hx => h.maps _ hx.2 ((extChartAt R p).map_source hx.1))

theorem derivative {x : M} (hx : x ∈ source p e) (v : TangentSpace R x) :
    fderiv ℝ e (extChartAt R p x) (chartD R p x v) =
      chartD R q (lift p q e x) (mfderiv R R (lift p q e) x v) :=
  (h.representative hx).deriv hx.1 hx.2
    ((h.regular.contMDiffAt ((open_source _ _).mem_nhds hx)).mdifferentiableAt (by simp)) v

theorem isometry {g : BilinearField R M} {g' : BilinearField R P}
    (ha : HasChartExtensions R R (id : M → M)) (hb : HasChartExtensions R R (id : P → P))
    (hm : ∀ y ∈ e.source, y ∈ (extChartAt R p).target → ∀ u v,
      chartMetric R g p y u v =
        chartMetric R g' q (e y) (fderiv ℝ e y u) (fderiv ℝ e y v)) :
    IsometryOn R R g g' (source p e) (lift p q e) := by
  refine ⟨open_source _ _,h.regular,h.extensions ha hb,?_⟩
  intro x hx u v
  have h₁ := chartMetric_map R g hx.1 u v
  have h₂ := chartMetric_map R g' (h.mapsTo x hx)
    (mfderiv R R (lift p q e) x u) (mfderiv R R (lift p q e) x v)
  rw [← h₁,hm _ hx.2 ((extChartAt R p).map_source hx.1),h.derivative hx,h.derivative hx,
    ← h.coordinate _ hx,h₂]

omit h [IsManifold R ∞ M] [IsManifold R ∞ P] in
theorem derivative_inverse {f : OpenPartialHomeomorph X X}
    (hf : ContDiffOn ℝ ∞ f f.source) (hi : ContDiffOn ℝ ∞ f.symm f.target)
    {x : X} (hx : x ∈ f.target) (u : X) :
    fderiv ℝ f (f.symm x) (fderiv ℝ f.symm x u) = u := by
  have hh := ((hf.contDiffAt (f.open_source.mem_nhds (f.map_target hx))).differentiableAt
    (by simp)).hasFDerivAt
  have h₁ := ((hi.contDiffAt (f.open_target.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun ((hh.comp x h₁).unique ((hasFDerivAt_id x).congr_of_eventuallyEq
    ((f.open_target.eventually_mem hx).mono fun _ hz => f.right_inv hz))) u

theorem isometry_pair {g : BilinearField R M} {g' : BilinearField R P}
    (h' : Transfer q p e.symm)
    (ha : HasChartExtensions R R (id : M → M)) (hb : HasChartExtensions R R (id : P → P))
    (hm : ∀ y ∈ e.source, y ∈ (extChartAt R p).target → ∀ u v,
      chartMetric R g p y u v =
        chartMetric R g' q (e y) (fderiv ℝ e y u) (fderiv ℝ e y v)) :
    IsometryOn R R g g' (h.homeo h').source (h.homeo h') ∧
    IsometryOn R R g' g (h.homeo h').target (h.homeo h').symm := by
  refine ⟨h.isometry ha hb hm,h'.isometry hb ha ?_⟩
  intro x hx hz u v
  rw [hm _ (e.map_target hx) (h'.maps _ hx hz),e.right_inv hx,
    derivative_inverse h.smooth h'.smooth hx,derivative_inverse h.smooth h'.smooth hx]

end Transfer
end Local
end Curvature.Einstein.Cap
