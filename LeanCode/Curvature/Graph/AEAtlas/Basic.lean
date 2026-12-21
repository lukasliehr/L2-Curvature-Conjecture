import Curvature.Weighted.Elliptic.Data
import Curvature.WaveAtlas.Restricted

/-!
# The common auxiliary charts for the initial pairs

In `st:fd030-3:ae-atlas` each auxiliary chart has a specified affine
transition into one of the full charts of the enlarged wave layout.
The same affine map applies to both tensors and every family member.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Graph.AEAtlas

open Harmonic (X metricMatrix)
open WaveAtlas (Layout)
open Weighted.Elliptic (CoreAtlas)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r H : ℝ} {N : ℕ}

/-- An affine restriction of a selected core chart or of the restricted end. -/
structure Patch (E : Layout Y r H N) (e : OpenPartialHomeomorph Y X) where
  i : E.Patches
  c : X
  s : ℝ
  pos : 0 < s
  atlas : e ∈ maximalAtlas S ∞ Y
  target : e.target = ball (0:X) 3
  inside : e.source ⊆ (E.θ i).source
  affine : ∀ p ∈ e.source, E.θ i p = c + s • e p

variable {E : Layout Y r H N} {e : OpenPartialHomeomorph Y X}

namespace Patch
variable (P : Patch E e)

def φ (x : X) := P.c + P.s • x

theorem map : MapsTo P.φ e.target (E.θ P.i).target := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := e.surjOn hx
  rw [φ,← P.affine p hp]
  exact (E.θ P.i).map_source (P.inside hp)

theorem maps : MapsTo P.φ (Weighted.ball 3) (WaveAtlas.Domains.D r H P.i) := by
  rw [← E.θ_target,WaveAtlas.ball_eq,← P.target]
  exact P.map

theorem transition {x : X} (hx : x ∈ e.target) :
    E.θ P.i ∘ e.symm =ᶠ[𝓝 x] P.φ := by
  filter_upwards [e.open_target.mem_nhds hx] with y hy
  rw [Function.comp_apply,P.affine _ (e.map_target hy),e.right_inv hy]
  rfl

theorem jacobian {x : X} (hx : x ∈ e.target) :
    fderiv ℝ (E.θ P.i ∘ e.symm) x = P.s • ContinuousLinearMap.id ℝ X := by
  rw [(P.transition hx).fderiv_eq]
  exact (((hasFDerivAt_id (𝕜 := ℝ) x).const_smul P.s).const_add P.c).fderiv

end Patch

variable [IsManifold S ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]

/-- The end chart and radius are those of the enlarged layout itself.
All auxiliary charts and the partition are fixed before the metric. -/
structure Geometry (E : Layout Y r H N) where
  core : CoreAtlas Y
  oneEnd : core.ne = 1
  radius : core.R₀ = H
  main : ∀ i, core.ends i = E.Φ
  patch : ∀ i, Patch E (core.cores i)

end Curvature.Graph.AEAtlas
