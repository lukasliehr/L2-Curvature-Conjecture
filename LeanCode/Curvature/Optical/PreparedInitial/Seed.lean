import Curvature.Optical.PreparedInitial.Seed.Cutoff
import Curvature.Optical.PreparedInitial.Seed.Variation
import Curvature.Initial.SelectedRound.Hessian

/-!
# Prepared cap seed

Definition 72.16 (`st:fm096-2:cap-seed`). Along a curve of directions,
every rotation patch gives the same inverse time at the fixed point.
On a great circle the two time derivatives in the implicit equations
are the differential and the diagonal round Hessian.
-/

open Filter Metric Set Manifold
open scoped Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.PreparedInitial.Seed

open Curvature.Initial
open Parabolic.Graph (Ambient Plane)
open Angular (Sphere)
open Annulus (CutoffInput Parameters)
open StripSelection (Frame family)
open Local.Rotation (Index project project_smooth)
open Local.RotationCover (small)
open ForcedStrip (Direction)
open SelectedAngular (jet hessian)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def parameters (i : Index) (γ : ℝ → Sphere) (t : ℝ) := project i (γ t).val

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}

theorem exists_choices (p : Parameters A) (C : Sharp.Cutoff) (H : Heat.Profiles)
    {n : ℝ → ℝ} (hn : Heat.Moments 64 n) (a : CutoffData.Spatial) :
    ∃ P : Choices p, P.fourier = C ∧ P.heat = H ∧ P.buffer.dyadic.n = n ∧ P.spatial = a := by
  obtain ⟨CD,T,hC,hT,hd⟩ := Annulus.normalized_data p
  have hc : 1 ≤ √2 * CD := one_le_mul_of_one_le_of_one_le (by norm_num) hC
  obtain ⟨D₀,CL,CG,εL,hw⟩ := SpatialImprovement.improve p _ hc
  let S : SelectedStrip.Preparation p :=
    ⟨⟨n,hn,Heat.Bands.Cutoff.standard⟩,CD,T,hC,hT,hd,√2 * CD,D₀,CL,CG,εL,le_rfl,hw⟩
  exact ⟨⟨S,rfl,C,H,a⟩,rfl,rfl,rfl,rfl⟩

namespace Choices

variable {p : Parameters A} (P : Choices p) (D : CutoffInput p)
    (hs : D.d.η.toReal ≤ P.threshold) (B : Frame)
    {x : Ambient} {w : Sphere} {γ : ℝ → Sphere} {i j : Index}

local notation "F" => P.graph D hs B
local notation "S" => P.strip.uniform D hs

theorem chart_jets (hc : ContinuousAt γ 0) (hi : γ 0 ∈ small.U i)
    (hx : x ∈ (F).inside (γ 0)) (m : ℕ) :
    iteratedDeriv m (Moving.time (family S i) x (parameters i γ)) 0 =
      iteratedDeriv m (fun t => (F).u (x,γ t)) 0 := by
  have ht : ContinuousAt (fun t => (x,γ t)) 0 := continuousAt_const.prodMk_nhds hc
  have ho : IsOpen (F).interiorSet := StripSelection.open_interior S B
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [hc.eventually ((small.open_set i).mem_nhds hi),
    ht.eventually (ho.mem_nhds (show (x,γ 0) ∈ (F).interiorSet from hx))] with t hw hy
  exact (StripSelection.inverse_eq S B hw (show x ∈ (F).inside (γ t) from hy).1).symm

theorem overlap (hc : ContinuousAt γ 0) (hi : γ 0 ∈ small.U i) (hj : γ 0 ∈ small.U j)
    (hx : x ∈ (F).inside (γ 0)) (m : ℕ) :
    iteratedDeriv m (Moving.time (family S i) x (parameters i γ)) 0 =
      iteratedDeriv m (Moving.time (family S j) x (parameters j γ)) 0 :=
  (P.chart_jets D hs B hc hi hx m).trans (P.chart_jets D hs B hc hj hx m).symm

theorem chart_variation (hc : ContDiffAt ℝ ∞ (fun t => (γ t).val) 0)
    (hi : γ 0 ∈ small.U i) (hx : x ∈ (F).inside (γ 0)) :
    Moving.Rule (family S i) x (parameters i γ)
      (iteratedDeriv 1 (fun t => (F).u (x,γ t)) 0)
      (iteratedDeriv 2 (fun t => (F).u (x,γ t)) 0) := by
  have hγ : ContinuousAt γ 0 := tendsto_subtype_rng.mpr hc.continuousAt
  rw [← P.chart_jets D hs B hγ hi hx,← P.chart_jets D hs B hγ hi hx]
  exact Moving.variation _ _ _ ((StripSelection.strict_iff S B hi x).mpr hx)
    ((project_smooth i).contDiffAt.comp 0 hc)

theorem round_variation (d : Direction w) (hi : w ∈ small.U i) (hx : x ∈ (F).inside w) :
    Moving.Rule (family S i) x (parameters i d.arc)
      (AngularChain.d (fun b => (F).u (x,b)) w d.tangentVector)
      (hessian (F).u w x d.tangentVector d.tangentVector) := by
  have h := P.chart_variation D hs B (γ := d.arc) (i := i) (x := x)
    d.arc_smooth.contDiffAt (by rwa [d.arc_zero]) (by rwa [d.arc_zero])
  have hu := (P.joint D hs B).contMDiffAt ((StripSelection.open_interior S B).mem_nhds
    (show (x,w) ∈ (F).interiorSet from hx))
  have hj := SelectedRound.jets hu d
  rw [← hj.1,← hj.2]
  exact h

end Choices
end Curvature.Optical.PreparedInitial.Seed
