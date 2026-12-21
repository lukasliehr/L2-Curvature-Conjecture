import Curvature.Restart.Selected.Small

/-!
# The graph product of the selected member

Use the original parameter derivative and the ambient metric of
the same wave collar. Both signs of time remain available in the
open product, including a neighbourhood of its zero slice.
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

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem comparison (t : Z.params.interval) (x : Y) (v : TangentSpace S x) :
    Real.exp (-(Z.c.C*Z.c.a)) * P.g α x v v ≤ (O.charts α).d.h t x v v ∧
    (O.charts α).d.h t x v v ≤ Real.exp (Z.c.C*Z.c.a) * P.g α x v v := by
  have hh : |t.val| < Z.c.a := abs_lt.mpr t.property
  have hc := mul_le_mul_of_nonneg_left hh.le (zero_le_one.trans Z.c.C_ge)
  have hv : 0 ≤ P.g α x v v := by
    rcases eq_or_ne v 0 with hz|hz
    · rw [hz,map_zero]
    exact ((P.metric α).positive x v hz).le
  have h := (O.charts α).comparison t x v
  exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hc)) hv).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hc) hv)⟩

theorem origin (t : interval.{u,v} p B) (ht : t.val = 0) (x : Y) :
    (f s (t,x)).val = 0 := by
  rw [f_apply,ht,s.data.vanish,SmoothMap.rep_zero,Pi.zero_apply,zero_add]

theorem product :
    GraphProduct (P.g α) (O.charts α).d (f s) Z.c.a Z.c.C
      (p.cJ/2) (1+2*(p.C.{u,v} B)^3) where
  metric := P.metric α
  complete := P.complete α
  positive := Z.c.a_pos
  one := Z.c.C_ge
  time := rfl
  zero := zero p B
  vacuum := (O.charts α).vacuum
  initial := (O.charts α).initial_metric
  lapse := (O.charts α).lapse
  comparison := comparison (O := O) (α := α)
  ordered := ordered s
  origin := origin s
  lower := half_pos p.margin.1
  speed := fun q => speed s q.1 q.2
  temporal := fun q => ((ordered s).past _ (spacelike s) _ (mem_range_self q)).1
  small := small s

end Curvature.Restart.Selected
