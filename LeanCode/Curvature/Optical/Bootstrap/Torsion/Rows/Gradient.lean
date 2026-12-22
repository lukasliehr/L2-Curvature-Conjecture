import Curvature.Optical.Bootstrap.Torsion.Rows.Spatial
import Curvature.Optical.Bootstrap.GraphSource.Differential
import Curvature.Optical.Bootstrap.Defect
import Curvature.Optical.Bootstrap.Mass
import Curvature.Optical.Bootstrap.Resolvent.Recovery

/-!
# Components of the weighted torsion gradient

For `st:fd112-2:torsion`, compare the real gradient on the
transported list with the ordinary screen derivative in each
lifted slot. The lapse derivative in the product rule is the
one-form used in the low-norm estimate. This also identifies
the full list entering `st:fd112-2:mass-row`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Optical.Bootstrap.Torsion

open Sharp (X Cutoff slab openSlab)
open Sharp.Frame (Leaf ListSpace)
open Angular (Space)
open Heat (Profiles)
open Heat.Parameter (Time)
open Massive.FaceTraces.Inputs (grad row)
open Tensor (oneFormEquiv)
open BroadFace.Chart (dP)
open Hodge.Geometry (inside)
open NormalFoliation

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {z : PlaneEvent} (hz : z ∈ openSlab s)

local notation "q" => A.setting.point z (And.left hz)
local notation "f" => A.setting.d.interior
local notation "l" => A.setting.openLift z (And.left hz)
local notation "e" => A.setting.e (Prod.fst z) (Prod.snd z)
local notation "B₀" => finBasis ℝ (ℝ × Space)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem gradient_entry (i j : Fin 2) :
    letI := tangent_finite 𝓘(ℝ,ℝ × Space) q
    bilinear ((f).torsionGradient B₀ q) (l (e i)).val (l (e j)).val =
      grad A.setting (A.setting.list A.setting.zeta) z i ![j] := by
  letI := tangent_finite 𝓘(ℝ,ℝ × Space) q
  let t : Time s := ⟨z.1,(inside hz.1).1⟩
  let L := A.family.leaf t
  have hs := L.spatial_apply (A.setting.zeta_smooth.slice t.property) z.2 (e i)
  have he := congrArg (fun u : ListSpace 1 => u ![j]) hs
  rw [Defect.one] at he
  rw [A.setting.spatial_zeta_open hz.1]
  exact he

theorem grad_product {r : ℕ} {u : PlaneEvent → ListSpace r}
    (hu : ContDiffOn ℝ ∞ u (Planar.strip s)) (hc : z ∈ Planar.strip s) (i : Fin 2) :
    grad A.setting (A.setting.n • u) z i =
      A.setting.list (dP A.setting.n) z ![i] • u z + A.setting.n z • grad A.setting u z i := by
  have hn := (CutTrace.smooth_slice A.setting.n_smooth hc.1).differentiable (by simp) z.2
  have hd := (CutTrace.smooth_slice hu hc.1).differentiable (by simp) z.2
  have he : A.setting.list (dP A.setting.n) z ![i] = fderiv ℝ (fun x => A.setting.n (z.1,x)) z.2 (e i) := by
    rw [Hodge.Setting.list,Defect.one,BroadFace.Chart.dP_apply]
    rfl
  change row A.setting (A.setting.n • u) i z = _ + _ • row A.setting u i z
  simp only [row,Pi.smul_apply',he,fderiv_fun_smul hn hd,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,Hodge.Components.action_smul,smul_sub]
  abel

theorem weighted_entry (hc : z ∈ Planar.strip s) (i j : Fin 2) :
    grad A.setting (A.setting.n • A.setting.list A.setting.zeta) z i ![j] =
      A.setting.list (dP A.setting.n) z ![i] * A.setting.list A.setting.zeta z ![j] +
      A.setting.n z * grad A.setting (A.setting.list A.setting.zeta) z i ![j] := by
  rw [grad_product A (Massive.Commutator.list_smooth A.setting A.setting.zeta_smooth) hc]
  rfl

theorem lapse_entry (i j : Fin 2) :
    letI := tangent_finite 𝓘(ℝ,ℝ × Space) q
    bilinear ((f).lapseTorsion q) (l (e i)).val (l (e j)).val =
      A.setting.list (dP A.setting.n) z ![i] * A.setting.list A.setting.zeta z ![j] := by
  letI := tangent_finite 𝓘(ℝ,ℝ × Space) q
  rw [Negative.lapseTorsion,(f).screen.outer_apply,A.setting.zeta_open hz.1,
    Hodge.Setting.list,Hodge.Setting.list,Defect.one,Defect.one,BroadFace.Chart.dP_apply]
  exact congrArg (· * oneFormEquiv X (A.setting.zeta z) (e j))
    (A.setting.dP_interior hz.1 A.setting.d.ambient.lapse_smooth.contMDiffOn
      (g := A.setting.n) (fun _ => rfl) (e i))

include hz in
theorem weighted_gradient (i j : Fin 2) :
    A.weightedGradient z ![i,j] = grad A.setting (A.setting.n • A.setting.list A.setting.zeta) z i ![j] := by
  letI := tangent_finite 𝓘(ℝ,ℝ × Space) q
  rw [SmallFace.weightedGradient,dif_pos hz]
  change bilinear ((f).weightedTorsion B₀ q) (l (e i)).val (l (e j)).val = _
  rw [(f).weighted_torsion_apply B₀ (A.setting.point_domain hz.1),lapse_entry A hz,
    gradient_entry A hz,weighted_entry A (inside hz.1)]
  rfl

end Curvature.Optical.Bootstrap.Torsion
