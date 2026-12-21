import Curvature.Registration.TerminalMargin.Inverse
import Curvature.Registration.GraphMetric
import Curvature.Registration.MatchedData.Cap

/-!
# The comparison on the enlarged domain

Part 6, `st:registration:comparison-margin:terminal`. The chosen
reference map has values in the original reference manifold. Only
the registration coordinates, used to measure displacement, need
a smooth extension to the entire physical slab.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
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
    (d : MatchedData p I g J t F γ I' g' J' τ)

local notation "T" => 𝓘(ℝ,Model)

/-- The repeated fields refer to a single choice of graph, lift and
isometry on the enlarged parameter set. The spatial domain is reduced
later to make the ambient isometry a topological embedding. -/
structure TerminalMargin (d : MatchedData p I g J t F γ I' g' J' τ) where
  terminal : p.σ = -1
  short : p.ℓ ≤ p.c
  P : Model → M
  h : Model → ℝ
  Φ : M → M'
  Y : M → Target
  regular : ContMDiff I D₄ ∞ Y
  sectionOn : SectionOn t Y P h (p.Eplus p.b₀)
  smooth : ContMDiffOn T I ∞ P (p.Eplus p.b₀)
  inverse_chart : ∀ z ∈ p.Eplus p.b₀, ∃ c : Temporal.ClockChart I J t (P z),
    ⇑c.e = Registration.coordinates t Y ∧ P =ᶠ[𝓝[p.Eplus p.b₀] z] c.e.symm
  columns : TerminalMargin.Columns p h
  open_image : IsOpen (P '' p.Eplus p.b₀)
  isometry : IsometryOn I I' g g' (P '' p.Eplus p.b₀) Φ
  future : ∀ x ∈ P '' p.Eplus p.b₀, ∀ v, d.physical.orientation.future x v →
    d.reference.orientation.future (Φ x) (mfderiv I I' Φ x v)
  chart : MapsTo Φ (P '' p.Eplus p.b₀) d.reference.y.source
  coordinates : EqOn (d.reference.y.toFun ∘ Φ) Y (P '' p.Eplus p.b₀)
  cap : ∀ q : Leaf J t d.c, q.val ∈ P '' p.Eplus p.b₀ →
    q ∈ d.ψ.source ∧ Φ q.val = (d.ψ q).val ∧
      mfderiv I I' Φ q.val (normal I g t q.val) = normal I' g' τ (Φ q.val)
  cap_inverse : ∀ x : X, ‖x‖ < p.R → P (0,x) = (d.capInverse x).val
  height : ∀ z ∈ p.Eplus p.b₀, h z ∈ Icc (-(1/4)) 0
  boost : ∀ z ∈ p.Eplus p.b₀, Boost.value I I' g g' t τ Φ (P z) ≤ 5/4
  estimates : ∀ z ∈ p.Eplus p.b₀, GraphMetric.Estimates d P h Φ (p.Eplus p.b₀) z
  speed : ∀ z ∈ p.Eplus p.b₀, ‖mvfderiv I (spatial Y) (P z) (normalVelocity I g t (P z))‖ ≤ p.C₁

namespace TerminalMargin

variable {d} (L : TerminalMargin d) {x : X} {z : Model}

abbrev U (_L : TerminalMargin d) := p.marginDomain
abbrev D (_L : TerminalMargin d) := p.comparisonDomain
abbrev inv := inverse p L.h

include L in
theorem interval : J.carrier = Icc p.b₀ 0 := by
  rw [d.physical.interval,p.lower_terminal L.terminal,p.upper_terminal L.terminal,
    CapParameters.b₀,max_eq_left (neg_le_neg L.short)]

include L in
theorem bottom : p.b₀ = -p.ℓ := max_eq_left (neg_le_neg L.short)

include L in
theorem relative : ∃ V : Set Model, IsOpen V ∧ L.U = V ∩ (J.carrier ×ˢ univ) := by
  rw [L.interval]
  exact p.margin_relative

theorem contains : L.D ⊆ L.U := p.comparison_subset

theorem subset : L.U ⊆ p.Eplus p.b₀ := p.margin_subset.trans p.compact_subset

theorem time (hz : z ∈ p.Eplus p.b₀) : t (L.P z) = z.1 := L.sectionOn.time z hz

theorem value (hz : z ∈ p.Eplus p.b₀) :
    d.reference.y.toFun (L.Φ (L.P z)) = Einstein.point (L.h z) z.2 :=
  (L.coordinates (mem_image_of_mem L.P hz)).trans (L.sectionOn.value z hz)

theorem space (hz : z ∈ p.Eplus p.b₀) : spatial L.Y (L.P z) = z.2 :=
  congrArg Prod.snd (L.sectionOn.left z hz)

theorem chart_space {z : M} (hq : z ∈ L.P '' p.Eplus p.b₀) :
    Einstein.spacePart (d.reference.y.toFun (L.Φ z)) = spatial L.Y z :=
  congrArg Einstein.spacePart (L.coordinates hq)

theorem inverse_left (hz : z ∈ L.U) : L.inv (graph L.h z) = z :=
  L.columns.inverse_left (p.margin_subset hz)

theorem inverse_germ (hz : z ∈ strip p L.h) :
    Coarea.ExtendsAt ∞ (strip p L.h) z L.inv := L.columns.strip_inverse_germ hz

theorem inverse_right (hz : z ∈ strip p L.h) :
    L.inv z ∈ L.D ∧ graph L.h (L.inv z) = z := by
  obtain ⟨s,hs,he,hv⟩ := L.columns.strip_inverse hz
  rw [inv,he]
  exact ⟨p.retained hz.1 hs,Prod.ext hv rfl⟩

theorem column (hx : ‖x‖ ≤ p.r₀ p.b₀) :
    (fun s => d.reference.y.toFun (L.Φ (L.P (s,x)))) '' Icc p.b₀ 0 =
      Einstein.spacetime '' (Icc (L.h (p.b₀,x)) 0 ×ˢ {x}) ∧ L.h (p.b₀,x) < 0 := by
  refine ⟨?_,(L.columns.lower hx).2⟩
  rw [← L.columns.column hx,image_image]
  exact image_congr (fun _ hs => L.value (p.retained_large hx hs))

end TerminalMargin
end Curvature.Registration
