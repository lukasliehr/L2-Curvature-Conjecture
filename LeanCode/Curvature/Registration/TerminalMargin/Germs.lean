import Curvature.Registration.TerminalMargin.Embedding

/-!
# Smooth extensions of the lift and its inverse

In `st:registration:comparison-margin:terminal` the real-time faces
are retained. In every physical chart the lift is the restriction
of an ambient smooth function. The inverse coordinate map also
extends from the original side in every such chart.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.TerminalMargin
open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)

variable {E H M N E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M'] [SecondCountableTopology M'] [MeasurableSpace M'] [BorelSpace M']
    [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] [IsManifold S ∞ N]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    {γ : BilinearField S N} {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    {g' : BilinearField I' M'} {J' : Time.Domain} {τ : M' → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : J', ChartedSpace X (Leaf J' τ s)] [∀ s : J', IsManifold S ∞ (Leaf J' τ s)]
    {d : MatchedData p I g J t F γ I' g' J' τ}

local notation "T" => 𝓘(ℝ,Model)

variable (L : TerminalMargin d) {x : X} {z : Model}

theorem lift_germ (hz : z ∈ p.Eplus p.b₀) (a : M)
    (ha : L.P z ∈ (extChartAt I a).source) :
    Coarea.ExtendsAt ∞ (p.Eplus p.b₀) z (extChartAt I a ∘ L.P) := by
  obtain ⟨c,he,hc⟩ := L.inverse_chart z hz
  obtain ⟨f,U,ho,hm,hf,hu⟩ := c.inverse _ c.mem a ha
  have heq : c.e (L.P z) = z := by rw [he]; exact L.sectionOn.left z hz
  have hk := c.mem_W c.mem
  rw [heq] at hm hk
  obtain ⟨V,hv,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hc
  obtain ⟨W,hw,ho',hw'⟩ := _root_.mem_nhds_iff.mp hv
  refine ⟨f,(U ∩ c.W) ∩ W,(ho.inter c.isOpen).inter ho',
    ⟨⟨hm,hk⟩,hw'⟩,hf.mono (fun _ hy => hy.1.1),?_⟩
  intro y hy
  have ht : y ∈ c.e.target := by
    rw [c.target]
    exact ⟨hy.2.1.2,L.interval.ge hy.1.1,trivial⟩
  have he' : L.P y = c.e.symm y := hsub ⟨hw hy.2.2,hy.1⟩
  rw [Function.comp_apply,he']
  exact (hu y ht hy.2.1.1).2

theorem inverse_coordinate_germ {q : M} (hq : q ∈ L.P '' p.Eplus p.b₀) (a : M)
    (ha : q ∈ (extChartAt I a).source) :
    ∃ (f : E → Model) (U : Set E), IsOpen U ∧ extChartAt I a q ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
      ∀ y ∈ (extChartAt I a).source, extChartAt I a y ∈ U →
        y ∈ L.P '' p.Eplus p.b₀ ∧ f (extChartAt I a y) = L.back y := by
  obtain ⟨z,hz,rfl⟩ := hq
  obtain ⟨c,he,_⟩ := L.inverse_chart z hz
  obtain ⟨f,U,ho,hm,hf,hu⟩ := c.forward _ c.mem a ha
  obtain ⟨V,hv,hx,hsub⟩ := chart_neighbourhood ha L.open_image (mem_image_of_mem L.P hz)
  refine ⟨f,U ∩ V,ho.inter hv,⟨hm,hx⟩,hf.mono inter_subset_left,?_⟩
  intro y hy hh
  have h := hsub _ hy hh.2
  exact ⟨h,((hu y hy hh.1).2.trans (congrFun he y)).trans (L.back_eq h).symm⟩

end Curvature.Registration.TerminalMargin
