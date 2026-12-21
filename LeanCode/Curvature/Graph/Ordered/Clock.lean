import Curvature.Graph.Ordered.Clock.Height
import Curvature.Graph.Ordered.Geometry
import Curvature.Graph.Clock

/-!
# The clock of the implicit ordered branch

For part (4) of `st:a15-graph:ordered`, apply the geometric
clock theorem on the exact smaller interval. The image is the
image of the original labels without any spatial restriction.
-/

open Set Filter IsManifold Manifold TopologicalSpace Module
open scoped Manifold ContDiff Topology Curvature.NormalFoliation Curvature.WaveAtlas.Local
open scoped Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Ordered
open Harmonic (X)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Weighted.Elliptic (JacobiData)
open SmoothMap (rep)
local notation "I" => 𝓘(ℝ,X)
local notation "R₁" => 𝓘(ℝ,ℝ)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [NoncompactSpace Y] {ι : Type*} {b : ℕ → ℝ} {P : Input L ι Λ M b} {Z : Plan L Λ M}
    (O : Output Z P) (α : ι) (D : JacobiData Y)
    {δ ρs C cJ : ℝ} (hd : δ ∈ Ico (-1/2:ℝ) 0)
    (d : D.Member (P.metric α) (P.k α))
    {Y₀ : Type*} [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [CompleteSpace Y₀]
    {F : Rectangle.Domain (D.core.XSpace δ) → Y₀} {J : D.core.XSpace δ ≃L[ℝ] Y₀}
    (B : Rectangle.Data (T Z/4) (radius Z D hd ρs) C F J)

open Rectangle (openSet width)

variable
    (hf : ContDiffOn ℝ ∞ F (openSet _ (T Z/4) (radius Z D hd ρs)))
    (hc : 0 < cJ)
    (hJoint : ContMDiffOn A₄ R₁ ∞
      (fun z : ℝ × Y => z.1 + rep D hd d (B.branch z.1) z.2)
      (Ioo (-(width (T Z/4) (radius Z D hd ρs) C)) (width (T Z/4) (radius Z D hd ρs) C) ×ˢ univ))
    (hspeed : ∀ t, |t| < aG (T Z/4) (radius Z D hd ρs) C cJ →
      ∀ y, cJ/2 ≤ 1 + rep D hd d (deriv B.branch t) y)
include hf hc hJoint hspeed

theorem clock_branch :
    Clock.Ordered X (height Z D hd d B cJ) ∧
      Clock.Spacelike (O.collar α).d (height Z D hd d B cJ) := by
  refine ⟨height_ordered Z D hd d B hf hc hJoint hspeed,fun t y v hv => ?_⟩
  exact graph_spacelike O α D hd d (B.branch_inside_aG (abs_lt_aG t))
    (q := fun w => height Z D hd d B cJ (t,w)) (fun _ => rfl) y v hv

theorem clock_image :
    let f := height Z D hd d B cJ
    let m := (O.collar α).d
    ∃ (U : Opens (Z.params.interval × Y))
        (e : (graphInterval (T Z/4) (radius Z D hd ρs) C cJ × Y) ≃ₘ^∞⟮A₄,A₄⟯ U)
        (θ : Z.params.interval × Y → ℝ),
      (U : Set _) = range (Clock.graphMap f) ∧
      (∀ q, (e q).val = (f q,q.2)) ∧
      (∀ p : U, θ p = (e.symm p).1.val) ∧ ContMDiffOn A₄ R₁ ∞ θ U ∧
      ∀ p ∈ U, clockSquare A₄ m.metric θ p < 0 ∧
        m.orientation.future p (-Curvature.gradient A₄ m.metric θ p) := by
  intro f m
  obtain ⟨h,hs⟩ := clock_branch O α D hd d B hf hc hJoint hspeed
  refine ⟨h.image,h.diffeo,h.theta,h.image_eq,h.diffeo_apply,?_,h.theta_smooth,fun p hp => ?_⟩
  · intro p
    obtain ⟨q,rfl⟩ := h.diffeo.surjective p
    exact (h.theta_apply q).trans
      (congrArg (fun w : graphInterval (T Z/4) (radius Z D hd ρs) C cJ × Y => w.1.val)
        (h.diffeo.symm_apply_apply q).symm)
  · exact ⟨(h.past m hs p hp).1,(h.past m hs p hp).2.2⟩

end Curvature.Graph.Ordered
