import Curvature.Graph.Ordered.Construction

/-!
# Restriction of the ordered solution to the selected interval

For `st:fd205-2:selected` the graph and its label derivative
are restrictions of one solution on the original open interval.
The bound for its time derivative uses evaluation on the same
linear space of representatives.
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

def halfWidth (p : Parameters Z) (B : ℕ → ℝ) := 3 * (p.width.{u,v} B / 2) / 4

def interval (p : Parameters Z) (B : ℕ → ℝ) : Opens ℝ :=
  ⟨Ioo (-halfWidth.{u,v} p B) (halfWidth.{u,v} p B),isOpen_Ioo⟩

theorem zero (p : Parameters Z) (B : ℕ → ℝ) : (0:ℝ) ∈ interval.{u,v} p B := by
  have hh := p.width_pos.{u,v} B
  change -halfWidth.{u,v} p B < 0 ∧ 0 < halfWidth.{u,v} p B
  unfold halfWidth
  constructor <;> linarith

variable (t : interval.{u,v} p B)
theorem time : |t.val| < p.width.{u,v} B := by
  have ht : |t.val| < 3*(p.width.{u,v} B / 2)/4 := abs_lt.mpr t.property
  linarith [abs_nonneg t.val]

def includeTime (t : interval.{u,v} p B) :
    Ordered.graphInterval (Ordered.T Z/4) p.ρ₁ (p.C.{u,v} B) p.cJ :=
  ⟨t.val,abs_lt.mp (by
    have hh : |t.val| < 3*(p.width.{u,v} B / 2)/4 := abs_lt.mpr t.property
    change |t.val| < p.width.{u,v} B / 2
    linarith [abs_nonneg t.val])⟩

def f (q : interval.{u,v} p B × Y) := s.graph (includeTime q.1,q.2)

theorem f_apply (y : Y) :
    (f s (t,y)).val = t.val + rep p.D p.range s.d (s.data.branch t) y := rfl

theorem in_strip (y : Y) : (f s (t,y)).val ∈ Strip.times Z :=
  Ordered.in_strip Z p.D p.range s.d (s.data.branch_inside_aG (time t)) y

theorem smooth : ContMDiff A₄ R₁ ∞ (f s) :=
  Ordered.restrict_joint s.joint
    (fun _ ht => abs_lt.mp ((time (⟨_,ht⟩ : interval.{u,v} p B)).trans_le
      (Ordered.aG_width ..))) (fun _ => rfl)

theorem speed_eq (y : Y) :
    Clock.speed X (f s) (t,y) =
      1 + rep p.D p.range s.d (deriv s.data.branch t) y := by
  have hh := s.data.height_deriv s.regular ((time t).trans_le (Ordered.aG_width ..))
    (Ordered.evaluation Z p.D p.range s.d y)
  exact Ordered.speed_eq (smooth s) t y
    (g := fun r => r + Ordered.evaluation Z p.D p.range s.d y (s.data.branch r))
    (fun _ => rfl) hh

theorem speed (y : Y) :
    Clock.speed X (f s) (t,y) ∈ Icc (p.cJ/2) (1+2*(p.C.{u,v} B)^3) := by
  rw [speed_eq]
  refine ⟨s.speed _ (time t) y,add_le_add le_rfl ?_⟩
  have hv := s.data.deriv_bound s.regular ((time t).trans_le (Ordered.aG_width ..))
  have hc := zero_le_one.trans (p.C_ge.{u,v} B)
  refine (le_abs_self _).trans ((Ordered.value_bound Z p.D p.range s.d _ y).trans ?_)
  exact (mul_le_mul (p.bounds.{u,v} B).2.1 hv (norm_nonneg _) hc).trans_eq (by ring)

theorem ordered : Clock.Ordered X (f s) :=
  ⟨ordConnected_Ioo,smooth s,fun q => (half_pos p.margin.1).trans_le (speed s q.1 q.2).1⟩

theorem spacelike : Clock.Spacelike (O.charts α).d (f s) :=
  fun t => s.clock.2 (includeTime t)

end Curvature.Restart.Selected
