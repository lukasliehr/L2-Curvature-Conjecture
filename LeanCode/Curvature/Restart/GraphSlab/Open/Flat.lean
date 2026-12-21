import Curvature.Restart.GraphSlab.Open.Basic

/-!
# Flattening in product labels

For `st:fd205-2:cauchy`, subtract the reference time in a
product chart. There is no inward half-space in the open slab.
The induced preferred chart of the fibre is the spatial component
of this same product chart.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace Module
open scoped ENNReal ContDiff Topology Manifold Real Curvature.NormalFoliation
noncomputable section

namespace Curvature.Restart.GraphSlab
open Harmonic (X)
open Graph.Clock (graphMap)
open NormalFoliation (Data)
open Temporal (Leaf inclusion FlatChart)
local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,ℝ × X)
local notation "R" => 𝓘(ℝ,ℝ)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    {J I : Opens ℝ}
variable {g₀ : BilinearField S Y} {d : Data (E := X) I Y} {f : J × Y → I}
    {a C l U : ℝ} (h : GraphProduct g₀ d f a C l U)

omit [IsManifold S ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y] in
private theorem transitions {e c : OpenPartialHomeomorph (J × Y) (ℝ × X)}
    (he : e ∈ maximalAtlas A ∞ (J × Y)) (hc : c ∈ maximalAtlas A ∞ (J × Y)) :
    ContDiffOn ℝ ∞ (e ∘ c.symm) (c.symm.trans e).source :=
  contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas he).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono inter_subset_left) inter_subset_right)

theorem no_end (p : J × Y) : clock p ∉ (domain h).ends := by
  let s : domain h := ⟨clock p,p.1.property⟩
  have hi : s.val ∈ interior (domain h).carrier :=
    mem_interior_iff_mem_nhds.mpr (J.isOpen.mem_nhds p.1.property)
  have he := ((domain h).interior_iff s).mp hi
  rw [(domain h).ends_iff]
  exact not_or.mpr ⟨mt ((domain h).mem_lowerEnd_iff s).mpr he.1,
    mt ((domain h).mem_upperEnd_iff s).mpr he.2⟩

def centered (p : J × Y) : OpenPartialHomeomorph (J × Y) (ℝ × X) :=
  (chartAt (ℝ × X) p).transHomeomorph (Homeomorph.subRight (p.1.val,(0:X)))

omit [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y] in
theorem centered_atlas (p : J × Y) : centered p ∈ maximalAtlas A ∞ (J × Y) := by
  have hc := chart_mem_maximalAtlas (I := A) (n := ∞) p
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  constructor
  · have hs : ContDiff ℝ ∞ (fun w : ℝ × X => w - (p.1.val,(0:X))) :=
      contDiff_id.sub contDiff_const
    exact hs.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hc)
  · have hs : ContDiff ℝ ∞ (fun w : ℝ × X => w + (p.1.val,(0:X))) :=
      contDiff_id.add contDiff_const
    exact (contMDiffOn_symm_of_mem_maximalAtlas hc).comp hs.contMDiff.contMDiffOn
      fun _ hy => hy

def flat (h : GraphProduct g₀ d f a C l U) (p : J × Y) :
    FlatChart A (domain h) clock p where
  e := (centered p).toPartialEquiv
  mem := mem_chart_source (ℝ × X) p
  open_source := (centered p).open_source
  continuous := (centered p).continuousOn
  continuous_inv := (centered p).continuousOn_symm
  W := (centered p).target
  isOpen := (centered p).open_target
  target := by
    ext z
    exact ⟨fun hz => ⟨hz,fun hm => (no_end h p hm).elim⟩,fun hz => hz.1⟩
  center := sub_self p.1.val
  level := fun q _ => (sub_eq_zero (a := q.1.val) (b := p.1.val)).symm
  forward := by
    intro q hq b hb
    let c := chartAt (ℝ × X) b
    rw [extChartAt_source] at hb
    refine ⟨centered p ∘ c.symm,(c.symm.trans (centered p)).source,
      (c.symm.trans (centered p)).open_source,⟨c.map_source hb,?_⟩,
      transitions (centered_atlas p) (chart_mem_maximalAtlas b),?_⟩
    · change c.symm (c q) ∈ (centered p).source
      rwa [c.left_inv hb]
    · intro z hz hu
      rw [extChartAt_source] at hz
      have hh : c.symm (c z) ∈ (centered p).source := hu.2
      rw [c.left_inv hz] at hh
      exact ⟨hh,congrArg (centered p) (c.left_inv hz)⟩
  inverse := by
    intro q hq b hb
    let c := chartAt (ℝ × X) b
    rw [extChartAt_source] at hb
    refine ⟨c ∘ (centered p).symm,((centered p).symm.trans c).source,
      ((centered p).symm.trans c).open_source,⟨(centered p).map_source hq,?_⟩,
      transitions (chart_mem_maximalAtlas b) (centered_atlas p),fun _ _ hz => ⟨by rw [extChartAt_source]; exact hz.2,rfl⟩⟩
    change (centered p).symm (centered p q) ∈ c.source
    rwa [(centered p).left_inv hq]

theorem flatten : letI := charts h
    ∀ s : domain h, ∀ p : Fibre h s, ∃ (e : FlatChart A (domain h) clock p.val)
      (χ : OpenPartialHomeomorph (Fibre h s) X),
      χ ∈ maximalAtlas S ∞ (Fibre h s) ∧
        χ.source = (inclusion (domain h) clock s) ⁻¹' e.e.source ∧
        ∀ q ∈ χ.source, e.e q.val = (0,χ q) := by
  letI := charts h
  letI := leafManifold h
  intro s p
  refine ⟨flat h p.val,chartAt X p,chart_mem_maximalAtlas p,?_,?_⟩
  · ext q
    change q.val.2 ∈ (chartAt X p.val.2).source ↔
      q.val.1 ∈ (chartAt ℝ p.val.1).source ∧ q.val.2 ∈ (chartAt X p.val.2).source
    rw [NormalFoliation.time_source]
    exact (and_iff_right (mem_univ _)).symm
  · intro q _
    exact Prod.ext (sub_eq_zero.mpr (q.property.trans p.property.symm)) (sub_zero _)

end Curvature.Restart.GraphSlab
