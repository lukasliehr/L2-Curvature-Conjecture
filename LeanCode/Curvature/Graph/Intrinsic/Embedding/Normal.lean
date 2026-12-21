import Curvature.Graph.Intrinsic.Embedding.Basic
import Curvature.Harmonic.Laplacian

/-!
# Smooth graph normals in the ambient charts

Use the graph clock only on its open image. Smoothness of
its metric gradient is checked in every ambient chart, before
the normal is restricted to the given slice.
-/

open Set Filter IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Curvature.NormalFoliation
noncomputable section

namespace Curvature.Graph.Intrinsic
open Harmonic (X)
open NormalFoliation (Data)
open NormalFoliation.Data (timeField)

local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "b₀" => Initial.basis
local notation "R₁" => 𝓘(ℝ,ℝ)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y]
    {J I : Opens ℝ} {f : J × Y → I} (h : Clock.Ordered X f)
    (d : Data (E := X) I Y) (hs : Clock.Spacelike d f) (s : J)


set_option maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false

open Atlas
include hs

theorem normal_coordinates {c : OpenPartialHomeomorph (I × Y) (ℝ × X)}
    (hc : c ∈ maximalAtlas A₄ ∞ (I × Y)) :
    ContDiffOn ℝ ∞ (vectorCoords c (Curvature.normal A₄ d.metric h.theta))
      (c.target ∩ c.symm ⁻¹' range (Clock.graphMap f)) := by
  let U := c.target ∩ c.symm ⁻¹' range (Clock.graphMap f)
  let G := coefficients c d.metric
  let L := vectorCoords c (Curvature.gradient A₄ d.metric h.theta)
  let r (z : ℝ × X) := -G z (L z) (L z)
  have ho : IsOpen U := c.isOpen_inter_preimage_symm h.local_diffeo.isOpen_range
  have hm := d.smooth.chart_metric hc
  have ht : ContDiffOn ℝ ∞ (h.theta ∘ c.symm) U :=
    contMDiffOn_iff_contDiffOn.mp (h.theta_smooth.comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono inter_subset_left) inter_subset_right)
  have hL : ContDiffOn ℝ ∞ L U := by
    refine ((hm.smooth_inverse.mono (show U ⊆ c.target from inter_subset_left)).clm_apply
      (ht.fderiv_of_isOpen ho (by simp))).congr ?_
    intro z hz
    obtain ⟨p,hp,rfl⟩ := c.surjOn hz.1
    have hu : p ∈ range (Clock.graphMap f) := (c.left_inv hp) ▸
      (show c.symm (c p) ∈ range (Clock.graphMap f) from hz.2)
    have hh := (h.theta_smooth.contMDiffAt (h.local_diffeo.isOpen_range.mem_nhds hu)).mdifferentiableAt
      (by simp)
    have hi := (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hp)).mdifferentiableAt
      (by simp)
    have he := mfderiv_comp_of_eq hh hi (c.left_inv hp)
    rw [mfderiv_eq_fderiv,c.left_inv hp] at he
    have hu' := hm.invertible _ (c.map_source hp)
    apply hu'.injective
    rw [hu'.self_apply_inverse]
    apply ContinuousLinearMap.ext
    intro v
    unfold L
    rw [coefficients_apply hc hp,vectorCoords_apply hc hp,ContinuousLinearEquiv.symm_apply_apply,
      d.smooth.gradient_pairing,he]
    rfl
  have hr : ContDiffOn ℝ ∞ r U :=
    (((hm.smooth.mono (show U ⊆ c.target from inter_subset_left)).clm_apply hL).clm_apply hL).neg
  intro z hz
  obtain ⟨p,hp,rfl⟩ := c.surjOn hz.1
  have hu : p ∈ range (Clock.graphMap f) := (c.left_inv hp) ▸
    (show c.symm (c p) ∈ range (Clock.graphMap f) from hz.2)
  have he (y : I × Y) (hy : y ∈ c.source) :
      r (c y) = -clockSquare A₄ d.metric h.theta y := by
    unfold r G L
    rw [coefficients_apply hc hy,vectorCoords_apply hc hy,ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have ha : 0 < r (c p) := by rw [he p hp]; exact neg_pos.mpr (h.past d hs p hu).1
  have hn := ho.mem_nhds hz
  apply ContDiffAt.contDiffWithinAt
  refine ((((hr.contDiffAt hn).sqrt ha.ne').inv (Real.sqrt_pos.mpr ha).ne').neg.smul
    (hL.contDiffAt hn)).congr_of_eventuallyEq ?_
  filter_upwards [hn] with z hz
  obtain ⟨y,hy,rfl⟩ := c.surjOn hz.1
  change _ = -(Real.sqrt (r (c y)))⁻¹ • L (c y)
  rw [vectorCoords_apply hc hy,he y hy]
  unfold L
  rw [vectorCoords_apply hc hy,Curvature.normal,map_smul]
  rfl

theorem normal_smooth (a : I × Y) :
    ContMDiffOn S A₄ ∞ (fun y => chartD A₄ a (graph f s y) (N h d s y))
      (graph f s ⁻¹' (extChartAt A₄ a).source) := by
  let c := chartAt (ℝ × X) a
  have hc := chart_mem_maximalAtlas (I := A₄) (n := ∞) a
  have hg := smooth_graph h s
  rw [extChartAt_source]
  have hm : MapsTo (c ∘ graph f s) (graph f s ⁻¹' c.source)
      (c.target ∩ c.symm ⁻¹' range (Clock.graphMap f)) := by
    intro y hy
    refine ⟨c.map_source hy,?_⟩
    change c.symm (c (graph f s y)) ∈ range (Clock.graphMap f)
    rw [c.left_inv hy]
    exact in_image s y
  refine ((normal_coordinates h d hs hc).contMDiffOn.comp
    ((contMDiffOn_of_mem_maximalAtlas hc).comp hg.contMDiffOn (fun _ hx => hx)) hm).congr ?_
  intro y hy
  rw [Function.comp_apply,Function.comp_apply,vectorCoords_apply hc hy,differential_apply]
  rfl

theorem spacelike :
    Hypersurface.Spacelike (E := X) d.metric (graph f s) (N h d s) d.orientation where
  spatial_dim := by simp [X]
  ambient_dim := by simp [finrank_prod,X]
  atlas := chartExtensions_of_smooth (contMDiff_id (I := A₄))
  ambient := d.lorentzian
  embedding := embedding h s
  smooth := smooth_graph h s
  positive := hs s
  normal_smooth := normal_smooth h d hs s
  unit := unit h d hs s
  normal := orthogonal h d s
  future := future h d hs s

end Curvature.Graph.Intrinsic
