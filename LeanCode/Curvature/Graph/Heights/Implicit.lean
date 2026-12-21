import Curvature.Graph.Heights.Implicit.Manifold
import Curvature.Graph.Heights.Translation.Continuity
import Curvature.Graph.Heights.Extension.First

/-!
# Smoothness of the height in the original labels

The final implicit step of `st:fd030-3:heights`. A local perturbation
of the equation for every coordinate ball suffices. Its solution is
identified with the given translated representative by convergence
to the base point and the local zero-graph equivalence. Evaluation
uses the continuous representative in the original label.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic Curvature.WaveAtlas.Local
noncomputable section

namespace Curvature.Graph.Heights

open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData)
open Labels (Index label)
open Rectangle (Domain pair Dy)
open SmoothMap (rep)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} (S : Selection p E)
    {Λ δ : ℝ} (D : JacobiData Y) (hd : δ ∈ Ico (-1/2:ℝ) 0)
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (d : D.Member hg k) (hc : E.Controlled g Λ)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

include hc in
theorem evaluate_move (i : Index S) (B : Ball S i) (s : ℝ) (v : ℝ → (D.core.XSpace δ)) :
    ∀ᶠ z : ℝ × X in 𝓝 (s,0),
      B.evaluate D hd d hc (B.pull D hd d z.2 (v z.1)) =
        rep D hd d (v z.1) ((label S i).symm (B.x₀+z.2)) := by
  have hh : Tendsto Prod.snd (𝓝 (s,(0:X))) (𝓝 (0:X)) := continuousAt_snd.tendsto
  exact (hh.eventually B.small_nhds).mono fun z hz =>
    (B.evaluate_apply D hd d hc (B.pull D hd d z.2 (v z.1))).trans
      (B.pull_center D hd d (h := z.2) hz (v z.1))


include hc in
theorem implicit_heights {F : Domain (D.core.XSpace δ) → V} {v : ℝ → D.core.XSpace δ}
    {U : Set (Domain (D.core.XSpace δ))} {J : Set ℝ}
    (hU : IsOpen U) (hJ : IsOpen J) (hF : ContDiffOn ℝ ∞ F U) (hv : ContinuousOn v J)
    (hin : ∀ t ∈ J, pair t (v t) ∈ U) (hz : ∀ t ∈ J, F (pair t (v t)) = 0)
    (hi : ∀ t ∈ J, (Dy F t (v t)).IsInvertible)
    (hloc : ∀ s ∈ J, ∀ i : Index S, ∀ B : Ball S i,
      ∃ G : (ℝ × X) × (D.core.XSpace δ) → V, ContDiffAt ℝ ∞ G ((s,0),v s) ∧
        (∀ᶠ u in 𝓝 (v s), G ((s,0),u) = F (pair s u)) ∧
        ∀ᶠ z : ℝ × X in 𝓝 (s,0), G (z,B.pull D hd d z.2 (v z.1)) = 0) :
    ContDiffOn ℝ ∞ v J ∧ ContMDiffOn 𝓘(ℝ,ℝ × X) 𝓘(ℝ,ℝ) ∞
      (fun z : ℝ × Y => z.1 + rep D hd d (v z.1) z.2) (J ×ˢ univ) :=
  Implicit.covered S (U := (D.core.XSpace δ)) (V := V) (F := F) (f := v) (O := U) (J := J)
    (rep D hd d) (fun _ B => B.pull D hd d) (fun _ B => B.evaluate D hd d hc)
    hU hJ hF hv hin hz hi hloc (fun _ B => B.pull_zero D hd d)
    (fun _ B t h => B.pull_joint D hd d (v := v) (s₀ := t) h)
    (fun i B t => evaluate_move S D hd d hc i B t v)

end Curvature.Graph.Heights
