import Curvature.Coulomb.TimeRecord.Window.Cut
import Curvature.Coulomb.TimeRecord.Window.Faces
import Curvature.Coulomb.TimeRecord.Window.Paths

/-!
# Verification on a framed phase window

Lemma `st:a20-reference-buffer:qualitative`. Let `[0,a] × ℝ³` be the initial normal product of a
smooth admissible normalized maximal development with a smooth adapted Coulomb frame and a framed
cover, `a > 0`. If the metric and the lapse have their smooth coefficient paths and the metric tends
to the Euclidean one at each fixed time, then the frame, the spatial and the temporal connection
have the displayed paths on `[0,a]`, and the smooth slice-normalized potential exists and is unique.
Both regularity fields hold on `[0,a]`, and on every `[0,s]`, `0 < s ≤ min(a,1)`, the restricted
data satisfy the window regularity. The phase levels, their regions and their measures restrict to
every closed subinterval.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coulomb.TimeRecord

open Angular (Sphere)
open Harmonic (X)
open Optical.Lapse (slab)
open Optical.NormalData (Sign)
open Restart.GraphSlab (interval)
open Strategy (Pair)
open Strategy.NormalGraph (SpaceData label_product)
open Strategy.Provisional (PhasePair)
open Temporal (Leaf)
open Terminal (FramedDevelopment leafLabel)

local notation "S₃" => 𝓘(ℝ,X)

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [SecondCountableTopology M]
    {a : ℝ} {ha : 0 < a} {g : BilinearField (𝓡∂ 4) M} {t : M → ℝ}
    [∀ s : interval ha, ChartedSpace X (Leaf (interval ha).toDomain t s)]
    [∀ s : interval ha, IsManifold 𝓘(ℝ,X) ∞ (Leaf (interval ha).toDomain t s)]
    {g₀ k₀ : BilinearField 𝓘(ℝ,X) X} {H : SpaceData g₀ k₀} {ι : X → M} {F : ℝ × X → M}
    {d : Development H.datum (𝓡∂ 4) (interval ha) g t ι F}

/-- The parametrization of a framed development as a normal product of its slab. -/
theorem framed_labels (P : FramedDevelopment ha d) :
    NormalLapse.Product (V := X) (𝓡∂ 4) P.slab.g P.slab.J P.slab.t F := by
  have p := label_product ha d P.smooth
  exact p

/-- The Cartesian labels of the initial leaf of a framed development, `x ↦ F(0,x) = ι x`. -/
def initialLabels (P : FramedDevelopment ha d) : X ≃ₘ^∞⟮S₃,S₃⟯ P.slab.Leaf P.slab.zero :=
  leafLabel P.slab (framed_labels P) P.slab.zero

theorem initialLabels_val (P : FramedDevelopment ha d) (x : X) :
    (initialLabels P x).val = ι x := d.initial x

/-- The conclusions of `st:a20-reference-buffer:qualitative` for the potential V. -/
structure WindowConclusion (P : FramedDevelopment ha d) (Q : PhasePair P.product)
    (V : Fin 3 × Pair → M → ℝ) : Prop where
  /-- The displayed paths, for the independent entries and for the full lowered matrices. -/
  paths : WindowPaths P.product
  /-- The potential is slice-normalized and smooth up to both caps. -/
  potential : P.IsPotential V
  unique : ∀ W, P.IsPotential W → W = V
  /-- `B` and `TB` belong to `L⁶(dx)` with spatial derivatives in `L²(dx)` at every time. -/
  energy : ∀ s ∈ Icc 0 a, ∀ k,
    LeafEnergy P.slab F s (V k) ∧ LeafEnergy P.slab F s (P.slab.setting.T (V k))
  /-- On every set of times V is the slice-normalized potential of the leaves. -/
  leaves : ∀ I : Set ℝ, P.slab.IsPotential I V ∧ ∀ W, P.slab.IsPotential I W →
    ∀ s : P.slab.J, s.val ∈ I → ∀ k, (fun z : P.slab.Leaf s => W k z.val) =ᵐ[P.slab.μ s]
      fun z => V k z.val
  /-- On every cut the restriction of V is the potential of the restricted frame and metric. -/
  restrict : ∀ (s : ℝ) (h₀ : 0 < s) (hs : s ≤ a),
    (P.slab.restrict h₀ hs).SmoothPotential fun k => V k ∘ P.slab.inc h₀ hs
  /-- Both regularity fields on the whole interval, for every `a > 0`. -/
  spatial : SpatialRecord P.product
  temporal : LabelRecord P.slab (framed_labels P) V
  /-- The window regularity on `[0,s]`, `0 < s ≤ min(a,1)`, in the restricted labels. -/
  window : ∀ (s : ℝ) (h₀ : 0 < s) (hs : s ≤ a), s ≤ 1 →
    WindowRegularity (P.slab.restrict h₀ hs) (P.slab.restrictLabels (initialLabels P) h₀ hs)
      fun k => V k ∘ P.slab.inc h₀ hs
  /-- The cut has the global label chart of the development. -/
  labels : ∀ (s : ℝ) (h₀ : 0 < s) (hs : s ≤ a), ∀ z ∈ slab s,
    P.slab.inc h₀ hs ((P.slab.restrict h₀ hs).coords
      (P.slab.restrictLabels (initialLabels P) h₀ hs) z) = F z
  /-- Levels, regions and measures of the phases on every closed subinterval. -/
  faces : ∀ (σ : Sign) (θ : Sphere) (v : ℝ), FaceRestriction Q σ θ v

/-- **Lemma** `st:a20-reference-buffer:qualitative`. The chart comparison of the phases is not
needed. -/
theorem framed_window (P : FramedDevelopment ha d) (Q : PhasePair P.product) {Λ ν : ℝ}
    (h : WindowInput P.product Λ ν) :
    ∃ V : Fin 3 × Pair → M → ℝ, WindowConclusion P Q V := by
  have p := framed_labels P
  obtain ⟨V,hV⟩ := time_record (S := P.slab) p P.coulomb (h.time_input P.cover)
  have hs : SpatialRecord P.product := (h.spatial_input P.cover).record
  exact ⟨V,{
    paths := h.window_paths P.cover
    potential := hV.record.potential
    unique := hV.unique
    energy := hV.energy
    leaves := hV.subinterval
    restrict := hV.restrict
    spatial := hs
    temporal := hV.record
    window := fun _ h₀ hs' h₁ => window_regularity P.slab p h₀ hs' P.coulomb hs hV.record h₁
    labels := fun _ h₀ hs' _ hz => cut_coords P.slab p h₀ hs' hz
    faces := fun σ θ v => face_restriction Q σ θ v }⟩

end Curvature.Coulomb.TimeRecord
