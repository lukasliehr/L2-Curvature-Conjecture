import Curvature.Optical.Potential.Geometry.Bridge

/-!
# Smooth lists in arbitrary smooth frames

For `st:fd096-1:acceleration-potential`, smoothness of the lists
does not require the parallel equation. Use one fixed spatial chart
near each parameter point. The same proof includes both time caps.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.BroadFace.Chart

open ClosedData
open Sharp (X)
open Sharp.Frame (Basis₂)
open Coarea (ExtendsAt)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s Λ : ℝ} (H : Chart s Λ E M) {χ : OpenPartialHomeomorph M E} {z : ℝ × X}

local notation "S" => 𝓘(ℝ,E)
local notation "D" => cylinder 0 s X
local notation "W" => cylinder 0 s E

variable (e : ℝ → X → Basis₂)
    (he : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × X => e z.1 z.2 i) (cylinder 0 s X))

def columnIn (χ : OpenPartialHomeomorph M E) (i : Fin 2) (z : ℝ × X) :=
  H.transport.ZIn χ z (e z.1 z.2 i)

theorem columnIn_mem (hχ : χ ∈ maximalAtlas S ∞ M) (hz : z ∈ D)
    (hx : H.x z ∈ χ.source) (i : Fin 2) :
    H.columnIn e χ i z ∈ (H.d.screenIn hχ (H.mem hz) hx).plane :=
  H.transport.ZIn_mem hχ (H.on_face hz) hx (e z.1 z.2 i)

include he

theorem smooth_columnIn (hχ : χ ∈ maximalAtlas S ∞ M) (hz : z ∈ D)
    (hx : H.x z ∈ χ.source) (i : Fin 2) :
    ContDiffWithinAt ℝ ∞ (H.columnIn e χ i) D z :=
  ((H.transport.smooth_ZIn hχ (H.on_face hz) hx).regular hz).clm_apply (he i z hz)

theorem list_smooth (hχ : χ ∈ maximalAtlas S ∞ M) (hz : z ∈ D)
    (hx : H.x z ∈ χ.source) {K : ℝ × E → Curvature.Chart.Form (ℝ × E)}
    (hK : ExtendsAt ∞ W (H.transport.ΦIn χ z) K) (i j : Fin 2)
    {G : ℝ × X → ℝ} (hG : ∀ y ∈ D, H.x y ∈ χ.source →
      G y = K (H.transport.ΦIn χ y) (H.columnIn e χ i y) (H.columnIn e χ j y)) :
    ContDiffWithinAt ℝ ∞ G D z := by
  have hc := (hK.comp (H.transport.smooth_ΦIn hχ (H.on_face hz) hx) hz
    (H.transport.maps χ)).regular hz
  have hd := H.smooth_columnIn e he hχ hz hx
  refine ((hc.clm_apply (hd i)).clm_apply (hd j)).congr_of_eventuallyEq_of_mem ?_ hz
  filter_upwards [H.transport.near (H.on_face hz) hx] with y hy using hG y hy.1.1 hy.2

theorem kP_list_smooth (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => bilinear (H.kP z) (e z.1 z.2 i) (e z.1 z.2 j)) D := by
  intro z hz
  let ρ := chartAt E (H.x z)
  have hρ : ρ ∈ maximalAtlas S ∞ M := chart_mem_maximalAtlas (H.x z)
  have hx : H.x z ∈ ρ.source := mem_chart_source _ _
  exact H.list_smooth e he hρ hz hx (H.d.kPIn_ext hρ (H.mem hz) hx) i j
    (fun y hy hy' => H.kP_chart hρ hy hy' _ _)

theorem chi_list_smooth (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => bilinear (H.χ z) (e z.1 z.2 i) (e z.1 z.2 j)) D := by
  intro z hz
  let ρ := chartAt E (H.x z)
  have hρ : ρ ∈ maximalAtlas S ∞ M := chart_mem_maximalAtlas (H.x z)
  have hx : H.x z ∈ ρ.source := mem_chart_source _ _
  exact H.list_smooth e he hρ hz hx (H.d.chiIn_ext hρ (H.mem hz) hx) i j
    (fun y hy hy' => H.chi_chart hρ hy hy' _ _)

end Curvature.Optical.BroadFace.Chart
