import Curvature.Registration.WaveHit.Basic
import Curvature.Introduction.Development.Slabs.Basic

/-!
# Shared label chart on a reversed prefix

The hypotheses of `st:fd217-1:wave-hit` use the actual closed cuts.
Each terminal chart of the reversed slab uses exactly the common
initial label chart on the specified open patch.
-/

open Filter MeasureTheory Module Set IsManifold Manifold Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Registration.WaveHit
open Harmonic (X)
open Scalar (Target)
open Einstein (point spacePart)
open SmallGraph (cylinder)
open Temporal (Leaf inclusion)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,Target)
local notation "B" => 𝓘(ℝ,Temporal.Model)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] {a b : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]

def graphs (h : Physical I g J t F 0 b γ) (G : Target → Chart.Form Target)
    (a : ℝ) (χ : OpenPartialHomeomorph N X) : Prop :=
  letI := h.reflection.charts (t := t)
  letI := h.reflection.manifold (t := t)
  ∃ (c : J) (e : OpenPartialHomeomorph (Leaf J (h.reflection.clock t) c) X),
    c.val = b ∧ SmallGraph.Conclusion h.reverse (cylinder a 6) G e (1/100) ∧
    χ.source = (h.reverse.slice c) ⁻¹' e.source ∧ ∀ x ∈ χ.source, e (h.reverse.slice c x) = χ x

open TimeCut (Cut restricted leafCharts leafManifold)
local notation "R" => (𝓡∂ 4)

section Prefix

variable {D : MaximalData} {L : Time.Forward} {ι : D.M → M} {X₀ : ℝ × D.M → M}
    [∀ s : L, ChartedSpace X (Leaf L.toDomain t s)]
    [∀ s : L, IsManifold S ∞ (Leaf L.toDomain t s)]

def prefixGraphs (d : Development D I L g t ι X₀)
    (hb : 0 < b) (hbJ : Icc 0 b ⊆ L.carrier) (G : Target → Chart.Form Target)
    (a : ℝ) (χ : OpenPartialHomeomorph D.M X) : Prop :=
  let K := Time.Domain.closedInterval hb
  let C := TimeCut.restrict d.space (K := K) hbJ
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := K) (J := L.toDomain) hbJ
  letI := leafManifold (t := t) (K := K) (J := L.toDomain) hbJ
  ∃ h : Physical R (C.metric g) K (restricted t K) (d.product.restrict (K := K) hbJ) 0 b D.g,
    h.Smooth ∧ graphs h G a χ

end Prefix

end Curvature.Registration.WaveHit
