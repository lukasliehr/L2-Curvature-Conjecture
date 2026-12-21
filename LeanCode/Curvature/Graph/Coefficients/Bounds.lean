import Curvature.Graph.Coefficients.Sample

/-!
# Metric derivatives at a sample point

The zeroth order is controlled by compactness, the first by the
sum of the two majorants, and every higher derivative by the
majorant with no lone first derivative.
-/

open Filter Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.Coefficients
open scoped Curvature.Graph.SpatialFlow Curvature.Graph.SmoothMap
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 600000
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

theorem H_to_D (s : Sample.{u,v} Z B m) : s.H ≤ s.D :=
  le_add_of_nonneg_right (Strip.maximum_nonneg _ _ _ _ _)

theorem one_D (s : Sample.{u,v} Z B m) :
    s.D ≤ |Envelopes.pointCost Z B m + Z.c.jet B 1| * 1 := by
  rw [mul_one]
  exact s.D_le.trans (le_abs_self _)

theorem higher_bound {k : ℕ} (hk : k ≤ m+1) (hk' : 1 ≤ k) (s : Sample.{u,v} Z B m) :
    ‖iteratedFDeriv ℝ k s.G s.center‖ ≤ 4^k * s.D := by
  rcases hk'.eq_or_lt with rfl | hl
  · have hb := SpatialFlow.metric_bound s.out s.label s.chart 1 s.time s.x
    exact hb.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left s.H_nonneg) (by positivity))
  · exact (s.higher (Finset.mem_Icc.mpr ⟨hl,hk.trans (le_max_right _ _)⟩)).trans
      (mul_le_mul_of_nonneg_left s.H_to_D (by positivity))

theorem metric_jets : JetBound (m+1) (center : Sample.{u,v} Z B m → Einstein.X) (fun _ => 1) G := by
  refine ⟨G_smooth,fun _ => zero_le_one,fun k hk => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl|hp
  · obtain ⟨C,hC,hb⟩ := FirstJets.uniform_bounds Z.c.C_ge Z.c.a
    refine ⟨C,zero_le_one.trans hC,fun i => ?_⟩
    rw [norm_iteratedFDeriv_zero,mul_one]
    exact (hb _ i.jet_mem).1
  let K := |Envelopes.pointCost Z B m + Z.c.jet B 1|
  exact ⟨4^k * K,by unfold K; positivity,fun s => by
    rw [mul_assoc]
    exact (higher_bound hk hp s).trans (mul_le_mul_of_nonneg_left s.one_D (by positivity))⟩

theorem slope_jets : JetBound m (center : Sample.{u,v} Z B m → Einstein.X) D (fun s => fderiv ℝ s.G) := by
  refine ⟨fun s => s.G_smooth.fderiv_right (by simp),D_nonneg,fun k hk => ?_⟩
  exact ⟨4^(k+1),by positivity,fun s => by
    rw [norm_iteratedFDeriv_fderiv]
    exact higher_bound (Nat.succ_le_succ hk) (by omega) s⟩

theorem second_jets : JetBound (m-1) (center : Sample.{u,v} Z B m → Einstein.X) H
    (fun s => fderiv ℝ (fderiv ℝ s.G)) := by
  refine ⟨fun s => (s.G_smooth.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp),
    H_nonneg,fun k hk => ?_⟩
  exact ⟨4^(k+2),by positivity,fun s => by
    rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
    exact s.higher (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)⟩

theorem compact_metric {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Sym 4 → F} (hf : ContDiffOn ℝ ∞ f Einstein.admissible) (n : ℕ) :
    JetBound n (fun i : Sample.{u,v} Z B m => i.G i.center) (fun _ => 1) (fun _ => f) :=
  JetBound.compact (fun i : Sample.{u,v} Z B m => i.G i.center) Einstein.isOpen_admissible (Einstein.canonicalSet_compact Z.c.C)
    (Einstein.canonicalSet_admissible (zero_lt_one.trans_le Z.c.C_ge)) hf
    (fun s => FirstJets.matrix_mem s.out s.label s.chart (Strip.time_flow Z s.time) s.x) _

theorem compact_state {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : SpatialFlow.Input → F} (hf : ContDiffOn ℝ ∞ f SpatialFlow.domain) (n : ℕ) :
    JetBound n (fun i : Sample.{u,v} Z B m => i.state i.base) (fun _ => 1) (fun _ => f) := by
  let π := fun c : Jet => (c.1,c.2.1)
  have hc : Continuous π := continuous_fst.prodMk continuous_snd.fst
  refine JetBound.compact (fun i : Sample.{u,v} Z B m => i.state i.base) SpatialFlow.domain_open
    ((FirstJets.isCompact_compactSet Z.c.C_ge Z.c.a).image hc) ?_ hf
    (fun s => ⟨s.jet s.base,s.jet_mem,rfl⟩) n
  rintro _ ⟨c,hc,rfl⟩
  have hh := FirstJets.compactSet_good Z.c.C_ge Z.c.a hc
  exact ⟨FirstJets.good_admissible hh,FirstJets.good_invertible hh⟩

theorem path_jets : JetBound (m+1) (base : Sample.{u,v} Z B m → Point) (fun _ => 1) (fun s => fderiv ℝ s.position) :=
  JetBound.velocity (l := timeMap) (a := path) pos_smooth metric_jets
    (compact_metric FirstJets.velocity_smooth _) velocity

theorem field_jets : JetBound (m+1) (base : Sample.{u,v} Z B m → Point) (fun _ => 1) field :=
  JetBound.along (l := timeMap) (a := path) pos_smooth metric_jets path_jets

theorem first_jets : JetBound m (base : Sample.{u,v} Z B m → Point) D first :=
  JetBound.along (l := timeMap) (a := path) pos_smooth slope_jets (path_jets.lower (by omega))

theorem second_on_path : JetBound (m-1) (base : Sample.{u,v} Z B m → Point) H second :=
  JetBound.along (l := timeMap) (a := path) pos_smooth second_jets (path_jets.lower (by omega))

end Sample
end Curvature.Graph.Coefficients
