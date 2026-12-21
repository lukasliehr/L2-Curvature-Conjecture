import Curvature.Graph.SmoothMap.Rows
import Curvature.Graph.JetBound.Flow
import Curvature.Graph.Envelopes.Basic
import Curvature.Graph.FirstJets
import Curvature.Graph.SpatialFlow.Basic
import Curvature.Graph.SpatialFlow.Metric

/-!
# Common bounds for evaluating the metric jets

Use one index for all data types, families, charts, label points
and first jets with the specified low parameters and a finite list
of common higher bounds. The index is held fixed when differentiating
the time and slope arguments.
-/

open Filter Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.Coefficients
open scoped Curvature.Graph.SpatialFlow Curvature.Graph.SmoothMap
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000
open Einstein (Sym)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open FirstJets (Jet)
local notation "I" => 𝓘(ℝ,X)
abbrev Point := ℝ × Slope

universe u v
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {B : ℕ → ℝ} {Z : Plan L Λ M} {m : ℕ}

structure Sample (Z : Plan L Λ M) (B : ℕ → ℝ) (m : ℕ) where
  A : Type u
  caps : ℕ → ℝ
  agree : ∀ j, 3 ≤ j → j ≤ max 3 (m+2) → caps j = B j
  input : Input L A Λ M caps
  out : Output Z input
  label : A
  chart : Strip.Index Z
  x : X
  here : x ∈ Labels.extended Z.selection chart
  base : Point
  time : base.1 ∈ Strip.times Z
  slope : ‖base.2‖ ≤ FirstJets.slope Z.c.C Z.c.a

namespace Sample
variable (s : Sample.{u,v} Z B m)

def G := Strip.matrix s.out s.label s.chart
def path (t : ℝ) := Strip.path s.out s.label s.chart (t,s.x)
def spatial (t : ℝ) := FirstJets.P s.out s.label s.chart (t,s.x)
def curvature (t : ℝ) := SpatialFlow.R s.out s.label s.chart (t,s.x)
def timeMap : StrongDual ℝ Point := ContinuousLinearMap.fst ℝ ℝ Slope
def position : Point → Einstein.X := s.path ∘ timeMap
def field := s.G ∘ s.position
def first := fderiv ℝ s.G ∘ s.position
def second := fderiv ℝ (fderiv ℝ s.G) ∘ s.position
def state (p : Point) : SpatialFlow.Input := (s.field p,s.spatial p.1)
def jet (p : Point) : Jet := (s.field p,s.spatial p.1,p.2)
def center := s.position s.base
def H := Envelopes.H s.out s.label s.chart m s.x
def D := s.H + Strip.maximum s.out s.label s.chart 1 s.x

theorem H_nonneg : 0 ≤ s.H := Envelopes.H_nonneg _ _ _ _ _
theorem D_nonneg : 0 ≤ s.D := add_nonneg s.H_nonneg (Strip.maximum_nonneg _ _ _ _ _)

theorem H_le : s.H ≤ Envelopes.pointCost Z B m :=
  (Envelopes.H_le s.out s.label s.chart m s.x).trans_eq
    (Envelopes.pointCost_congr Z s.caps m s.agree)

theorem D_le : s.D ≤ Envelopes.pointCost Z B m + Z.c.jet B 1 := by
  refine add_le_add s.H_le ((Strip.maximum_le s.out s.label s.chart le_rfl s.x).trans_eq ?_)
  exact Z.c.jet_congr le_rfl (fun j hj hj' => by omega)

theorem D_sq : s.D * s.D ≤ (2 * (1 + |Envelopes.pointCost Z B m|)) * s.H := by
  have hh := Envelopes.two_le_H s.out s.label s.chart m s.x
  have h₁ := Strip.maximum_nonneg s.out s.label s.chart 2 s.x
  have h₂ := mul_le_mul_of_nonneg_right (s.H_le.trans (le_abs_self _)) s.H_nonneg
  change _ ≤ s.H at hh
  unfold D
  nlinarith [sq_nonneg (s.H - Strip.maximum s.out s.label s.chart 1 s.x)]

theorem higher {k : ℕ} (hk : k ∈ Envelopes.orders m) :
    ‖iteratedFDeriv ℝ k s.G s.center‖ ≤ 4^k * s.H := by
  refine (SpatialFlow.metric_bound s.out s.label s.chart k s.time s.x).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (Finset.single_le_sum (f := fun j => Strip.maximum s.out s.label s.chart j s.x)
    (fun j _ => Strip.maximum_nonneg _ _ _ _ _) hk).trans
      (le_add_of_nonneg_left (sq_nonneg _))

theorem G_smooth : ContDiffAt ℝ ∞ s.G s.center :=
  (Z.D.metric_smooth s.out.W.Q s.label (Strip.key Z s.chart)).contDiffAt
    ((Einstein.Iteration.isOpen_openSlab _).mem_nhds (Strip.path_mem s.out s.label s.chart s.time s.x))

theorem pos_smooth : ContDiffAt ℝ ∞ s.position s.base :=
  ((Strip.path_smooth s.out s.label s.chart).contDiffAt
    ((SpatialFlow.open_box _).mem_nhds
      ⟨Strip.time_flow Z s.time,mem_univ s.x⟩)).comp _ (contDiffAt_fst.prodMk contDiffAt_const)

theorem jet_mem : s.jet s.base ∈ FirstJets.compactSet Z.c.C Z.c.a :=
  FirstJets.entry_mem s.out s.label s.chart s.time s.here s.slope

theorem jet_good : s.jet s.base ∈ FirstJets.good :=
  FirstJets.compactSet_good Z.c.C_ge _ s.jet_mem

theorem velocity : ∀ᶠ z in 𝓝 s.base,
    HasDerivAt s.path (FirstJets.V (s.field z)) z.1 := by
  filter_upwards [continuous_fst.continuousAt.eventually
    (isOpen_Ioo.eventually_mem (Strip.time_flow Z s.time))] with z hz
  rw [FirstJets.V_eq (M := s.field z) (Einstein.canonicalSet_admissible (zero_lt_one.trans_le Z.c.C_ge)
    (FirstJets.matrix_mem s.out s.label s.chart hz s.x))]
  exact SpatialFlow.path_time s.out s.label s.chart hz s.x

end Sample
end Curvature.Graph.Coefficients
