import Curvature.Restart.Selected.Small
import Curvature.Green.Conventions.Distance
import Curvature.WaveAtlas.EndCaps

/-!
# Limits in the original end

For `st:fd205-2:selected` the height derivative in the parameter
uses the linear C¹ representative of the branch derivative.
The derivative along the labels is computed in the original
chart, using equality of the inverse chart germs on the tail.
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

open Green (endCap endTail)
variable (t : interval.{u,v} p B)

theorem speed_tail (ε : ℝ) (hε : 0 < ε) :
    ∃ H : ℝ, R < H ∧ ∀ y ∈ endTail L.Φ H, |Clock.speed X (f s) (t,y) - 1| < ε := by
  let w := deriv s.data.branch t.val
  let u := rep p.D p.range s.d w
  have hh := (Labels.representative_bounds p.D p.range s.d w
    (SmoothMap.rep_smooth p.D p.range s.d w) (SmoothMap.rep_ae p.D p.range s.d w)).1
  have he : p.D.core.Vanishes u := p.D.core.decay p.range.2
    (hh.trans_lt (ENNReal.mul_lt_top (p.D.core.lowBudget_finite p.D.Λ p.range) enorm_lt_top))
  obtain ⟨H,hH,h⟩ := he ε hε
  refine ⟨max H Z.H,by linarith [le_max_right H Z.H,Z.band.large],fun y hy => ?_⟩
  have hl : max H Z.H < ‖L.Φ y‖ := hy.2
  have hy' : y ∈ Z.E.Φ.source :=
    Z.band.enlarged.source.ge ⟨hy.1,(le_max_right _ _).trans_lt hl⟩
  have hm : y ∈ endTail p.D.endChart H := by
    rw [p.he]
    exact ⟨hy',by rw [mem_preimage,Z.band.enlarged.same hy']; exact (le_max_left _ _).trans_lt hl⟩
  rw [speed_eq,add_sub_cancel_left,← Real.norm_eq_abs]
  exact h p.D.index y hm

def original (x : X) := (f s (t,L.Φ.symm x)).val

theorem derivative_tail (ε : ℝ) (hε : 0 < ε) :
    ∃ H : ℝ, R < H ∧ ∀ y ∈ endTail L.Φ H, ‖fderiv ℝ (original s t) (L.Φ y)‖ < ε := by
  obtain ⟨H,hH,h⟩ := Ordered.gradient_decay α p.D p.he p.hr p.range s.d
    (Z.atlas P α).1 (s.data.branch t) ε hε
  refine ⟨max H Z.H,by linarith [le_max_right H Z.H,Z.band.large],fun y hy => ?_⟩
  have hl : max H Z.H < ‖L.Φ y‖ := hy.2
  have hx : L.Φ y ∈ Z.E.Φ.target :=
    Z.E.end_target.symm.le ((le_max_right _ _).trans_lt hl)
  have he : original s t =ᶠ[𝓝 (L.Φ y)] read s t none := by
    filter_upwards [Z.E.Φ.open_target.eventually_mem hx] with z hz
    change (f s (t,L.Φ.symm z)).val = (f s (t,Z.E.Φ.symm z)).val
    rw [Z.band.enlarged.end_restriction.inverse hz]
  rw [he.fderiv_eq,read_eq,fderiv_const_add]
  exact h _ ((le_max_left _ _).trans_lt hl)

theorem speed_limit :
    Tendsto (fun y => Clock.speed X (f s) (t,y)) (cocompact Y) (𝓝 1) := by
  rw [Green.cocompact_iff]
  intro ε hε
  obtain ⟨H,_,h⟩ := speed_tail s t ε hε
  exact ⟨endCap L.Φ H,L.compact_cap H,fun y hy => h y (not_not.mp hy)⟩

theorem derivative_limit :
    Tendsto (fun y => fderiv ℝ (original s t) (L.Φ y)) (cocompact Y) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨H,_,h⟩ := derivative_tail s t ε hε
  filter_upwards [(L.compact_cap H).compl_mem_cocompact] with y hy
  rw [dist_zero_right]
  exact h y (not_not.mp hy)

end Curvature.Restart.Selected
