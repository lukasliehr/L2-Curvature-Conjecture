import Curvature.Graph.Heights.Translation.Continuity
import Curvature.Graph.Heights.Translation.Recovery

/-!
# Label translations and recovered equation variables

For `st:fd030-3:heights` the translated representative is exact
on the whole label manifold. The untransformed slope is recovered
pointwise and the ordered Hessian is recovered almost everywhere
on the original open coordinate ball.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Heights.Ball
open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData CoreAtlas)
open Labels (Index label working read)
open SmoothMap (rep rep_ae rep_add repLinear)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N}
    {S : Selection p E} {i : Index S} (P : Ball S i)
    {δ : ℝ} (D : JacobiData Y) (hd : δ ∈ Ico (-1/2:ℝ) 0)
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (d : D.Member hg k) {h x : X}

set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

open Conjugation (row adjusted)

theorem pull_slope (hh : P.small h) (u : D.core.XSpace δ) (hx : x ∈ P.O) :
    fderiv ℝ (read S i (rep D hd d (P.pull D hd d h u))) x =
      P.movedFirst h (fderiv ℝ (read S i (rep D hd d u))) x :=
  P.recovered_slope hh (P.classical D hd d u) (fun _ hx' => P.pull_read D hd d hh u hx') hx

theorem pull_second (hh : P.small h) (u : D.core.XSpace δ) :
    Graph.second (working S i) (read S i (rep D hd d (P.pull D hd d h u))) =ᵐ[P.μ]
      P.movedSecond h (fderiv ℝ (read S i (rep D hd d u)))
        (Graph.second (working S i) (read S i (rep D hd d u))) :=
  P.recovered_second hh (P.weak_two D hd d u) (P.weak_two D hd d (P.pull D hd d h u))
    (fun _ hx => P.pull_read D hd d hh u hx)

theorem pull_row (hh : P.small h) (u : D.core.XSpace δ) (hx : x ∈ P.O) :
    row P h x (fderiv ℝ (read S i (rep D hd d (P.pull D hd d h u))) x) =
      fderiv ℝ (read S i (rep D hd d u)) (P.move h x) := by
  rw [P.pull_slope D hd d hh u hx,P.row_moved hh]

theorem pull_adjusted (hh : P.small h) (u : D.core.XSpace δ) :
    ∀ᵐ x ∂P.μ, adjusted P h x (fderiv ℝ (read S i (rep D hd d (P.pull D hd d h u))) x)
      (Graph.second (working S i) (read S i (rep D hd d (P.pull D hd d h u))) x) =
        Graph.second (working S i) (read S i (rep D hd d u)) (P.move h x) := by
  filter_upwards [P.pull_second D hd d hh u,ae_restrict_mem P.O.isOpen.measurableSet]
    with x hH hx
  rw [P.pull_slope D hd d hh u hx,hH,P.adjusted_moved hh]

end Curvature.Graph.Heights.Ball
