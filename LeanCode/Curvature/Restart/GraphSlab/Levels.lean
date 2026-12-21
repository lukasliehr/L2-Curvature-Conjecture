import Curvature.Restart.GraphSlab.Speed
import Curvature.Introduction.Development.Slabs.Basic
import Curvature.Geometry.TimeCut

/-!
# Restricting the graph product to a closed interval

For Lemma 134.15 the cut uses the literal time preimage.
Transport the speed bound through its full-rank inclusion and
apply the closed product criterion to the unchanged label map.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Real Curvature.NormalFoliation
noncomputable section

namespace Curvature.Restart.GraphSlab
open Harmonic (X)
open NormalFoliation (Data)
open Graph
open Graph.Clock (speed slope graphMap spatialGradient)
local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
local notation "A" => 𝓘(ℝ,ℝ × X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    {J I : Opens ℝ}
    {g₀ : BilinearField S Y} {d : Data (E := X) I Y} {f : J × Y → I}
    {a C l U : ℝ} (h : GraphProduct g₀ d f a C l U)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

open TimeCut (Cut restricted restrict leafCharts)
local notation "A₄" => 𝓡∂ 4

variable {b : ℝ} (hb : 0 < b) (hJ : Icc (0:ℝ) b ⊆ (J : Set ℝ))

def interval {b : ℝ} (hb : 0 < b) : Time.Forward where
  toDomain := Time.Domain.closedInterval hb
  zero := left_mem_Icc.mpr hb.le
  nonneg := fun _ hz => hz.1
  positive := ⟨b,right_mem_Icc.mpr hb.le,hb⟩

abbrev Slab (J : Opens ℝ) (Y : Type*) {b : ℝ} (hb : 0 < b) :=
  Cut (clock (J := J) (Y := Y)) (interval hb).toDomain

def product (hb : 0 < b) (hJ : Icc (0:ℝ) b ⊆ (J : Set ℝ)) :
    Icc (0:ℝ) b × Y ≃ₜ Slab J Y hb where
  toFun z := ⟨(⟨z.1.val,hJ z.1.property⟩,z.2),z.1.property⟩
  invFun z := (⟨z.val.1.val,z.property⟩,z.val.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    exact (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
      continuous_snd).subtype_mk _
  continuous_invFun := by
    exact ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
      _).prodMk (continuous_snd.comp continuous_subtype_val)

omit [ChartedSpace X Y] [IsManifold S ∞ Y] [ConnectedSpace Y] [T2Space Y]
    [SecondCountableTopology Y] in
theorem product_level (z : Icc (0:ℝ) b × Y) :
    restricted clock (interval hb).toDomain (product hb hJ z) = z.1.val := rfl

theorem levels (hb : 0 < b) (hJ : Icc (0:ℝ) b ⊆ (J : Set ℝ))
    (hopen : letI := charts h; Temporal.Space A (metric d f) (domain h) clock) :
    letI := charts h
    let K := (interval hb).toDomain
    let sub : K.carrier ⊆ (domain h).carrier := hJ
    let P := restrict hopen sub
    letI := P.charts
    ∀ s : K, Causal.Cauchy A₄ (P.metric (metric d f))
      (normal A₄ (P.metric (metric d f)) (restricted clock K))
      ((A₄).boundary (Slab J Y hb)) (restricted clock K) s.val := by
  letI := charts h
  letI := leafManifold h
  let K := (interval hb).toDomain
  have sub : K.carrier ⊆ (domain h).carrier := hJ
  let P := restrict hopen sub
  letI := P.charts
  letI := P.manifold
  letI := leafCharts (t := clock (Y := Y) (J := J)) sub
  have he := P.temporalSpace hopen sub
  have hs : ContMDiff A S 1 (Prod.snd : J × Y → Y) := projection_smooth.of_le (by simp)
  have hc := bounded_speed h hopen.slab.metric.toSmoothMetric hopen.slab.timelike
  exact Causal.closed_levels he (c := b) rfl h.metric h.complete (product hb hJ)
    (product_level hb hJ) (hs.comp (P.smooth.of_le (by simp)))
    (P.speed_bound hopen.slab.metric hopen.slab.clock hs hc)

end Curvature.Restart.GraphSlab
