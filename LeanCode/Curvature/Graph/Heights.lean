import Curvature.Graph.Heights.Residual.Pull
import Curvature.Graph.Heights.Implicit

/-!
# Joint smoothness by moving the spatial labels

Lemma 28.24. At each point of the given branch, use the same local
equation over the ball and the same implicit solution at all small
translations. Joint convergence puts the translated height inside
both required open domain conditions.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Curvature.Graph.SmoothMap
noncomputable section

namespace Curvature.Graph.Heights
open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData)
open Labels (Index label working read)
open SmoothMap (rep)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} {S : Selection p E} {i : Index S} (P : Ball S i)
    {Λ δ : ℝ} {D : JacobiData Y} {hd : δ ∈ Ico (-1/2:ℝ) 0}
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    {d : D.Member hg k} {U : Set (Rectangle.Domain (D.core.XSpace δ))}
    {F : Rectangle.Domain (D.core.XSpace δ) → d.atlas.Y δ}
    (e : Equation S D hd d U F) {s : ℝ} {J : Set ℝ} {v : ℝ → D.core.XSpace δ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open scoped Curvature.Weighted.Elliptic Curvature.WaveAtlas.Local
open Rectangle (pair Dy)
namespace Equation
variable (hc : E.Controlled g Λ)

theorem eventually_changed (hU : IsOpen U) (hJ : IsOpen J)
    (hv : ContinuousOn v J) (hin : ∀ t ∈ J, pair t (v t) ∈ U)
    (hz : ∀ t ∈ J, F (pair t (v t)) = 0) (hs : s ∈ J) :
    ∀ᶠ z : ℝ × X in 𝓝 (s,0),
      e.changed P hc (z,P.pull D hd d z.2 (v z.1)) = 0 := by
  let w := fun z : ℝ × X => P.pull D hd d z.2 (v z.1)
  have hw : Tendsto w (𝓝 (s,0)) (𝓝 (v s)) := by
    have hh : ContinuousAt w (s,0) := P.pull_joint D hd d (hv.continuousAt (hJ.mem_nhds hs))
    have h₀ : w (s,0) = v s := P.pull_zero D hd d _
    rwa [ContinuousAt,h₀] at hh
  have ha : Tendsto (fun z : ℝ × X => (z,w z)) (𝓝 (s,0)) (𝓝 ((s,0),v s)) :=
    tendsto_id.prodMk_nhds hw
  have hp : Tendsto (fun z : ℝ × X => pair z.1 (w z)) (𝓝 (s,0)) (𝓝 (pair s (v s))) :=
    ((WithLp.prodContinuousLinearEquiv 1 ℝ ℝ (D.core.XSpace δ)).symm.continuous.tendsto _).comp
      (continuousAt_fst.tendsto.prodMk_nhds hw)
  filter_upwards [continuousAt_fst.tendsto.eventually (hJ.eventually_mem hs),
    continuousAt_snd.tendsto.eventually P.small_nhds,
    ha.eventually ((e.allowed_open P hc).eventually_mem (e.allowed_zero P hc (hin s hs))),
    hp.eventually (hU.eventually_mem (hin s hs))] with z hj hm ha' hp'
  exact e.changed_root P hc (hin z.1 hj) (hz z.1 hj) hm ha' hp'

include e hc in
theorem heights (hU : IsOpen U) (hJ : IsOpen J) (hF : ContDiffOn ℝ ∞ F U)
    (hv : ContinuousOn v J) (hin : ∀ t ∈ J, pair t (v t) ∈ U)
    (hz : ∀ t ∈ J, F (pair t (v t)) = 0)
    (hi : ∀ t ∈ J, (Dy F t (v t)).IsInvertible) :
    ContDiffOn ℝ ∞ v J ∧ ContMDiffOn 𝓘(ℝ,ℝ × X) 𝓘(ℝ,ℝ) ∞
      (fun z : ℝ × Y => z.1 + rep D hd d (v z.1) z.2) (J ×ˢ univ) := by
  apply implicit_heights S D hd d hc (V := d.atlas.Y δ) (F := F) (v := v) hU hJ hF hv hin hz hi
  intro t ht i B
  exact ⟨e.changed B hc,e.changed_smooth B hc hU hF (hin t ht),
    .of_forall fun _ => e.changed_zero B hc _ _,e.eventually_changed B hc hU hJ hv hin hz ht⟩

end Equation
end Curvature.Graph.Heights
