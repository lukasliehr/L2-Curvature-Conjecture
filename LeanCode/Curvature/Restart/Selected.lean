import Curvature.Restart.Selected.Gradient
import Curvature.Restart.Selected.Lapse
import Curvature.Restart.GraphBounds.Lapse
import Curvature.Restart.GraphProduct.Fibre

/-!
# Lapse normalization for the selected graph product

Lemma `st:fd205-2:selected`. The two factors of the numerator
and the spatial correction on the graph use the same height.
The compact exception set lies in the entire geometric fibre
of the graph clock in its open image.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Real Curvature.NormalFoliation
open scoped Curvature.Weighted.Elliptic Curvature.Graph.Ordered.Banach
noncomputable section

namespace Curvature.Restart.Selected
open Graph
open Graph.Ordered (Parameters Solution)
open Graph.SmoothMap (rep)
open Graph.Clock (graphMap)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "R₁" => 𝓘(ℝ,ℝ)
universe u v
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {ι : Type u} {B : ℕ → ℝ} {P : Input L ι Λ M B} {Z : Plan L Λ M}
    {p : Parameters Z} {O : Output Z P} {α : ι} (s : Solution p O α)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

variable (t : interval.{u,v} p B)

def n (q : Z.params.interval × Y) :=
  Curvature.lapse A₄ (O.charts α).d.metric (ordered s).theta q

theorem normalized :
    Tendsto (fun y => n s (graphMap (f s) (t,y))) (cocompact Y) (𝓝 1) := by
  let d := (O.charts α).d
  let ν (y : Y) := d.lapseValue (graphMap (f s) (t,y))
  have hv : Tendsto ν (cocompact Y) (𝓝 1) :=
    selected_lapse O α (fun y => f s (t,y)) (in_strip s t)
  have he (y : Y) :
      n s (graphMap (f s) (t,y)) =
        ν y * Clock.speed X (f s) (t,y) / √(1 - ν y ^ 2 * normSq s t y) :=
    (product s).lapse_eq (t,y)
  simp_rw [he]
  have hh := (hv.mul (speed_limit s t)).div
    (((tendsto_const_nhds (x := (1:ℝ))).sub ((hv.pow 2).mul (normSq_limit s t))).sqrt)
    (by norm_num)
  simpa only [one_pow,mul_zero,sub_zero,Real.sqrt_one,one_mul,div_one] using! hh

theorem compact_exception (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set ((product s).level t), IsCompact K ∧
      ∀ p ∉ K, |n s p.val - 1| < ε := by
  obtain ⟨K,hK,h⟩ := (Green.cocompact_iff _ _).mp (normalized s t) ε hε
  let e := (product s).labels t
  refine ⟨e.symm '' K,hK.image e.symm.continuous,fun p hp => ?_⟩
  have hn : e p ∉ K := fun h' => hp ⟨e p,h',e.symm_apply_apply p⟩
  have he : graphMap (f s) (t,e p) = p.val := congrArg Subtype.val (e.symm_apply_apply p)
  rw [← he]
  exact h _ hn

end Curvature.Restart.Selected
