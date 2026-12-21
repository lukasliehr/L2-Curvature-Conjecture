import Curvature.Graph.Coefficients.Bounds
import Curvature.Graph.SpatialFlow.Chain

/-!
# First spatial derivative along the flow

Solve the derivative bounds in order. The first spatial derivative
has a bounded smooth coefficient times one metric derivative.
For the normalized second derivative the differentiated flow
equation has only a second derivative or two first derivatives.
This gives the smaller majorant at every order, including zero.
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

universe u v
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {B : ℕ → ℝ} {Z : Plan L Λ M} {m : ℕ}

namespace Sample

theorem plain_first : JetBound m (base : Sample.{u,v} Z B m → Point) (fun _ => 1) first :=
  first_jets.change_weight (fun _ => zero_le_one) (abs_nonneg _) one_D

theorem spatial_zero : JetBound 0 (base : Sample.{u,v} Z B m → Point) (fun _ => 1) (fun s => s.spatial ∘ timeMap) := by
  obtain ⟨C,hC,hc⟩ := FirstJets.uniform_bounds Z.c.C_ge Z.c.a
  refine JetBound.of_zero (fun s => ?_) (fun _ => zero_le_one) (zero_le_one.trans hC)
    (fun s => by rw [mul_one]; exact (hc _ s.jet_mem).2.2.1)
  exact ((SpatialFlow.P_smooth_time s.out s.label s.chart s.x).contDiffAt
    (isOpen_Ioo.mem_nhds (Strip.time_flow Z s.time))).comp _ timeMap.contDiff.contDiffAt

theorem spatial_time (s : Sample.{u,v} Z B m) :
    ∀ᶠ z in 𝓝 s.base, HasDerivAt s.spatial
      (SpatialFlow.Plinear (s.state z) (s.first z)) z.1 := by
  filter_upwards [continuous_fst.continuousAt.eventually
    (isOpen_Ioo.eventually_mem (Strip.time_flow Z s.time))] with z hz
  have hh := ((SpatialFlow.P_smooth_time s.out s.label s.chart s.x).contDiffAt
    (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)
  have he : deriv s.spatial z.1 = _ := SpatialFlow.P_time_coeff s.out s.label s.chart hz s.x
  exact he ▸ hh.hasDerivAt

theorem spatial_jets : JetBound (m+1) (base : Sample.{u,v} Z B m → Point) (fun _ => 1) (fun s => s.spatial ∘ timeMap) := by
  have hP := JetBound.driven (x := (base : Sample.{u,v} Z B m → Point))
    (l := timeMap) (a := spatial) (u := field) (z := first) (A := SpatialFlow.Plinear)
    (field_jets.lower (Nat.le_succ m)) plain_first spatial_zero
    (compact_state SpatialFlow.Plinear_smooth m) spatial_time
  have hs := (field_jets.lower (Nat.le_succ m)).prod hP
  exact JetBound.time_succ timeMap spatial_zero
    (((compact_state SpatialFlow.Plinear_smooth m).comp hs).act plain_first) spatial_time

theorem state_jets : JetBound (m+1) (base : Sample.{u,v} Z B m → Point) (fun _ => 1) state := field_jets.prod spatial_jets

theorem slope_jets_plain : JetBound (m+1) (base : Sample.{u,v} Z B m → Point) (fun _ => 1) (fun _ => Prod.snd : Sample.{u,v} Z B m → Point → Slope) := by
  let L : Point →L[ℝ] Slope := ContinuousLinearMap.snd ℝ _ _
  exact JetBound.linear (g := fun _ => L) (FirstJets.slope_pos Z.c.C_ge Z.c.a).le
    (norm_nonneg L) (fun _ => le_rfl) slope _

theorem jet_jets : JetBound (m+1) (base : Sample.{u,v} Z B m → Point) (fun _ => 1) jet :=
  field_jets.prod (spatial_jets.prod slope_jets_plain)

theorem compact_jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Jet → F} (hf : ContDiffOn ℝ ∞ f FirstJets.good) (n : ℕ) :
    JetBound n (fun i : Sample.{u,v} Z B m => i.jet i.base) (fun _ => 1) (fun _ => f) :=
  JetBound.compact (fun i : Sample.{u,v} Z B m => i.jet i.base) FirstJets.good_open (FirstJets.isCompact_compactSet Z.c.C_ge Z.c.a)
    (FirstJets.compactSet_good Z.c.C_ge Z.c.a) hf jet_mem n

theorem evaluate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Jet → F} (hf : ContDiffOn ℝ ∞ f FirstJets.good) :
    JetBound (m+1) (base : Sample.{u,v} Z B m → Point) (fun _ => 1) (fun i => f ∘ i.jet) :=
  (compact_jet hf _).comp jet_jets

end Sample
end Curvature.Graph.Coefficients
