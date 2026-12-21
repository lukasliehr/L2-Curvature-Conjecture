import Curvature.Graph.Coefficients.State

/-!
# Time derivatives in the time and slope space

A single time derivative gains either a full second jet or a second
factor from the first jet. Taking the derivatives jointly in time
and slope afterwards preserves this bound. This distinction is
essential for the weighted L² and L⁶ estimates in the graph map.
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


def rate : Point := (1,0)

theorem field_time : JetBound m (base : Sample.{u,v} Z B m → Point) D (fun s z => fderiv ℝ s.field z rate) := by
  have hd := (path_jets.{u,v} (Z := Z) (B := B) (m := m)).const_apply rate
  have hv := first_jets.{u,v} (Z := Z) (B := B) (m := m)
  have hf := hv.apply (hd.lower (Nat.le_succ m))
  simp only [mul_one] at hf
  refine hf.congr fun s => ?_
  have he := s.pos_smooth.continuousAt.eventually
    ((s.G_smooth.of_le (JetBound.finite 1)).eventually (by simp))
  filter_upwards [he,((s.pos_smooth.of_le (JetBound.finite 1)).eventually (by simp))]
    with z hf' hp
  rw [field,fderiv_comp z (hf'.differentiableAt (by simp)) (hp.differentiableAt (by simp))]
  rfl

theorem spatial_rate : JetBound m (base : Sample.{u,v} Z B m → Point) D
    (fun s z => fderiv ℝ (s.spatial ∘ timeMap) z rate) := by
  have hd := ((compact_state (Z := Z) (B := B) (m := m) SpatialFlow.Plinear_smooth m).comp
    (state_jets.lower (Nat.le_succ m))).act first_jets
  exact (JetBound.time timeMap hd spatial_time).const_apply rate

theorem jet_rate : JetBound m (base : Sample.{u,v} Z B m → Point) D (fun s z => fderiv ℝ s.jet z rate) := by
  have hz : JetBound m (base : Sample.{u,v} Z B m → Point) D (fun _ _ => (0:Slope)) := by
    refine ⟨fun _ => contDiffAt_const,D_nonneg,fun k _ => ⟨0,le_rfl,fun _ => ?_⟩⟩
    simp
  refine (field_time.prod (spatial_rate.prod hz)).congr fun s => ?_
  have ha := ((field_jets.smooth s).of_le (JetBound.finite 1)).eventually (by simp)
  have hc := ((spatial_jets.smooth s).of_le (JetBound.finite 1)).eventually (by simp)
  filter_upwards [ha,hc] with z h₁ h₂
  have he := ((h₁.differentiableAt (by simp)).hasFDerivAt.prodMk
    ((h₂.differentiableAt (by simp)).hasFDerivAt.prodMk
      (ContinuousLinearMap.snd ℝ ℝ Slope).hasFDerivAt)).fderiv
  exact (DFunLike.congr_fun he rate).symm

theorem first_time : JetBound (m-1) (base : Sample.{u,v} Z B m → Point) H (fun s z => fderiv ℝ s.first z rate) := by
  have hh := (second_on_path.{u,v} (Z := Z) (B := B) (m := m)).apply ((path_jets.const_apply rate).lower (by omega : m-1 ≤ m+1))
  simp only [mul_one] at hh
  refine hh.congr fun s => ?_
  have he := s.pos_smooth.continuousAt.eventually
    (((s.G_smooth.fderiv_right (m := ∞) (by simp)).of_le
      (JetBound.finite 1)).eventually (by simp))
  filter_upwards [he,((s.pos_smooth.of_le (JetBound.finite 1)).eventually (by simp))]
    with z hf' hp
  rw [first,fderiv_comp z (hf'.differentiableAt (by simp)) (hp.differentiableAt (by simp))]
  rfl

end Sample
end Curvature.Graph.Coefficients
