import Curvature.Connection.Temporal.Background
import Curvature.LowReference.Arrays
import Curvature.Strategy.Framed.Slab
import Curvature.Strategy.Reference.Bootstrap

/-!
# Regularity fields of a framed reference window

Definition `st:fm180-3:window-regularity`. A maximal slab over `[0,a]` with a smooth adapted frame
is read in global Cartesian labels. The first record holds the paths of the metric, the curvature
and the spatial connection. The second record holds the paths of the temporal connection and of
`D_x(□B)` for the smooth normalized potential B. Both records make sense for every `a > 0`. The
definition itself adds `a ≤ 1` and the Coulomb condition.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal NNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coulomb.TimeRecord

open Bel (ChartPoint)
open Connection.Temporal (InterPath)
open Coulomb.Window (LpPath)
open Harmonic (X)
open LowReference (arrayField spaceGradient)
open Optical.Lapse (Framed slab)
open Sobolev (axis)
open Strategy (Pair Slab)

local notation "S₃" => 𝓘(ℝ,X)

universe u

variable {ι : Type*} [Fintype ι]

/-- The array U is continuous on `[0,a]` with values in `L^p(dx)`, with the square sum of its
components as length. -/
abbrev ArrayPath (a : ℝ) (p : ℝ≥0∞) (U : ι → ChartPoint → ℝ) : Prop :=
  LpPath (Icc 0 a) p volume fun t (x : X) => arrayField U (t,x)

/-- The array U is continuous on `[0,a]` with values in the intersection of the spaces `L^p(dx)`,
`p ∈ P`, with the sum of the norms. -/
abbrev ArrayMeet (a : ℝ) (P : Finset ℝ≥0∞) (U : ι → ChartPoint → ℝ) : Prop :=
  InterPath (Icc 0 a) P volume fun t (x : X) => arrayField U (t,x)

/-- Field (1) of `st:fm180-3:window-regularity`, over `[0,a]` with any `a > 0`. The metric has its
Cartesian components, the second form k and all 256 curvature entries are read in the frame, and `A`
consists of its independent lowered entries. The derivatives `∂` and `(T,∂)` act on scalar entries.
The norm of the curvature in `H¹(dx)` is the square sum of the norms of `𝐑` and `D_x𝐑`. -/
structure SpatialRecord {a : ℝ} (B : Framed a) : Prop where
  comparison : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ z ∈ slab a, ∀ v : X,
    Λ⁻¹ * ‖v‖ ^ 2 ≤ B.g z v v ∧ B.g z v v ≤ Λ * ‖v‖ ^ 2
  metric : ArrayPath a ⊤ fun (k : Fin 3 × Fin 3) z => B.g z (axis k.1) (axis k.2)
  density : LpPath (Icc 0 a) ⊤ volume fun t (x : X) => B.density (t,x)
  curvature : ArrayPath a 2 B.R
  curvature_sobolev : ∃ C : ℝ≥0, ∀ t ∈ Icc 0 a,
    eLpNorm (fun x : X => arrayField B.R (t,x)) 2 volume ^ 2 +
      eLpNorm (fun x : X => spaceGradient (arrayField B.R) (t,x)) 2 volume ^ 2 ≤ C
  second_bounded : ∃ C : ℝ, ∀ z ∈ slab a,
    ‖arrayField (fun (k : Fin 3 × Fin 3) => B.kk k.1 k.2) z‖ ≤ C
  connection_bounded : ∃ C : ℝ, ∀ z ∈ slab a, ‖arrayField B.pairs z‖ ≤ C
  connection : ArrayPath a 2 B.pairs
  connection_full : ArrayPath a 2 (B.full B.pairs)
  gradient_bounded : ∃ C : ℝ≥0, ∀ t ∈ Icc 0 a,
    eLpNorm (fun x : X => arrayField (B.d B.pairs) (t,x)) 2 volume +
      eLpNorm (fun x : X => arrayField (B.d B.pairs) (t,x)) ⊤ volume ≤ C

section Window

variable (S : Slab.{u}) (Ψ : X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero) (V : Fin 3 × Pair → S.M → ℝ)

/-- The entries of `□V` in the labels. The scalar wave operator `□ = tr 𝐃²` of the spacetime acts on
each entry. -/
def waveEntries (k : Fin 3 × Pair) (z : ChartPoint) : ℝ := S.setting.box (V k) (S.coords Ψ z)

/-- Field (2) of `st:fm180-3:window-regularity`, over the interval of S of any positive length. `V`
is the smooth representative of the slice-normalized real potential of (N4), with all eighteen
entries `(B_j)_{αβ}`, `j = 1,2,3` and `α < β`. The last path is the Cartesian differential of the
eighteen entries of `□V`. -/
structure TemporalRecord : Prop where
  potential : S.SmoothPotential V
  temporal : ArrayMeet S.τ {4,⊤} (S.framed Ψ).pairs₀
  gradient : ArrayMeet S.τ {2,3} ((S.framed Ψ).d (S.framed Ψ).pairs₀)
  second : ArrayPath S.τ (3/2) ((S.framed Ψ).d ((S.framed Ψ).d (S.framed Ψ).pairs₀))
  time : ArrayPath S.τ (42/13) ((S.framed Ψ).dt (S.framed Ψ).pairs₀)
  time_gradient : ArrayPath S.τ (14/9) ((S.framed Ψ).d ((S.framed Ψ).dt (S.framed Ψ).pairs₀))
  wave : LpPath (Icc 0 S.τ) 2 volume fun t (x : X) =>
    spaceGradient (arrayField (waveEntries S Ψ V)) (t,x)

/-- **Definition** `st:fm180-3:window-regularity`. The two regularity fields of a maximal slab over
`[0,a]`, `0 < a ≤ 1`, with a smooth adapted Coulomb frame and global Cartesian labels Ψ. The
potential V is unique, by `SmoothPotential.unique`. -/
structure WindowRegularity : Prop where
  time : S.τ ≤ 1
  coulomb : S.setting.Coulomb
  spatial : SpatialRecord (S.framed Ψ)
  temporal : TemporalRecord S Ψ V

end Window

/-- The convention on the two caps. At every point of the closed slab the derivative of a smooth
field along the frame is the limit of its ordinary derivatives at interior points. The statement
applies again to the derivatives. -/
theorem interior_trace {κ : Type*} {a : ℝ} (B : Framed a) {U : κ → ChartPoint → ℝ}
    (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab a)) {z : ChartPoint} (hz : z ∈ slab a) (k : Fin 4 × κ) :
    (𝓝[interior (slab a)] z).NeBot ∧
      Tendsto (fun y => fderiv ℝ (U k.2) y (B.e k.1 y)) (𝓝[interior (slab a)] z)
        (𝓝 (B.full U k z)) := by
  refine ⟨mem_closure_iff_nhdsWithin_neBot.mp (LowReference.window_closure B.length hz), ?_⟩
  have hc := ((B.full_smooth hU k).continuousOn z hz).mono_left
    (nhdsWithin_mono z interior_subset)
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  change fderivWithin ℝ (U k.2) (slab a) y (B.e k.1 y) = _
  rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hy)]

end Curvature.Coulomb.TimeRecord
