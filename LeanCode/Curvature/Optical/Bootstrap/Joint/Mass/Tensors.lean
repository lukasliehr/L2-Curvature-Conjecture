import Curvature.Optical.Bootstrap.Joint.Mass.Forms

/-!
# Tensor contractions in the joint mass system

For `st:fd112-2:mass` the gradient is paired with all four
entries of the outgoing shear. The same bilinear map applies to
the two one-form products. The incoming trace multiplies the full
shear square.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint.Mass

open Sharp (X Cutoff openSlab)
open Sharp.Frame (ListSpace)
open Angular (Space)
open Heat (Profiles)
open Hodge.Geometry (inside)
open NormalFoliation
open Sobolev (Gradient)
open Massive.Correction.Bilinear (second_list)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {z : PlaneEvent} (hz : z ∈ openSlab s)

local notation "q" => A.setting.point z (And.left hz)
local notation "f" => A.setting.d.interior
local notation "l" => A.setting.openLift z (And.left hz)
local notation "e" => A.setting.e (Prod.fst z) (Prod.snd z)
local notation "H" => A.setting.list A.H
local notation "TwoForm" => Tensor.Field (ℝ × Space) (ClosedData.times 0 s × Space) 0 2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem shearPair_eq (hg : ∀ i j : Fin 2, A.weightedGradient z ![i,j] =
    Resolvent.gradient A (A.setting.list A.setting.zeta) z i ![j]) :
    A.shearPair z (A.weightedGradient z) =
      pairGrad (H z) (Resolvent.gradient A (A.setting.list A.setting.zeta) z) := by
  rw [SmallFace.shearPair,pairGrad_apply]
  simp only [second_list,CutTrace.second,hg]

private theorem pair_gradient {T : TwoForm} {g : Gradient 2 (ListSpace 1)}
    (hh : ∀ i j : Fin 2, letI := tangent_finite 𝓘(ℝ,ℝ × Space) q
      bilinear (T q) (l (e i)).val (l (e j)).val = g i ![j]) :
    (f).screen.pair (f).chiHat T q = pairGrad (H z) g := by
  letI := tangent_finite 𝓘(ℝ,ℝ × Space) q
  have hp := A.setting.point_domain hz.1
  have he := A.setting.openLift_ortho hz.1 (A.setting.ortho (inside hz.1))
  rw [(f).screen.pair_sum hp he,pairGrad_apply]
  simp only [Basis.map_apply,A.setting.h_open hz.1,hh,second_list,CutTrace.second]

theorem dnZeta_eq :
    (f).screen.pair (f).chiHat (f).lapseTorsion q = pairGrad (H z) (dnZeta A z) :=
  pair_gradient A hz (Torsion.lapse_entry A hz)

theorem zetaSquare_eq :
    (f).screen.pair (f).chiHat (f).torsionSquare q = pairGrad (H z) (zetaSquare A z) := by
  refine pair_gradient A hz ?_
  intro i j
  letI := tangent_finite 𝓘(ℝ,ℝ × Space) q
  rw [Negative.torsionSquare,(f).screen.outer_apply,A.setting.zeta_open hz.1,
    A.setting.zeta_open hz.1,zetaSquare,Integrated.term,WeakRay.tensor_apply,
    PiLp.smul_apply,Hodge.Setting.list,Defect.one,Defect.one]
  rfl

theorem hatPair_eq :
    (f).screen.pair (f).chiHat (f).chiBarHat q = hatPair A z := by
  letI := tangent_finite 𝓘(ℝ,ℝ × Space) q
  have hp := A.setting.point_domain hz.1
  have he := A.setting.openLift_ortho hz.1 (A.setting.ortho (inside hz.1))
  change _ = ⟪H z,A.setting.list A.HBar z⟫_ℝ
  rw [(f).screen.pair_sum hp he,inner_two]
  simp only [Basis.map_apply,A.setting.h_open hz.1,A.setting.chiBarHat_open hz.1,
    second_list,CutTrace.second]

theorem shear_sq :
    (f).screenNorm (f).chiHat q ^ 2 = ⟪H z,H z⟫_ℝ := by
  letI := tangent_finite 𝓘(ℝ,ℝ × Space) q
  have hp := A.setting.point_domain hz.1
  rw [(f).screenNorm_sq hp,A.setting.h_norm_open hz.1,A.setting.list_pair A.H A.H (inside hz.1)]

end Curvature.Optical.Bootstrap.Joint.Mass
