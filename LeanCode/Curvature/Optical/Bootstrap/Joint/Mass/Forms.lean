import Curvature.Optical.Bootstrap.Joint.Mass.Products
import Curvature.Optical.Bootstrap.Torsion.Rows

/-!
# One-form pairings in the mass equation

For `st:fd112-2:mass` read the trace gradient and the logarithmic
lapse differential in the same lifted frame as the torsion and
the two mixed entries of the second form.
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
open Tensor (oneFormEquiv)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {z : PlaneEvent} (hz : z ∈ openSlab s)

local notation "q" => A.setting.point z (And.left hz)
local notation "f" => A.setting.d.interior
local notation "l" => A.setting.openLift z (And.left hz)
local notation "e" => A.setting.e (Prod.fst z) (Prod.snd z)
local notation "One" => ListSpace 1
local notation "Form" => Tensor.Field (ℝ × Space) (ClosedData.times 0 s × Space) 0 1

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

private theorem pair_one {F G : Form} {u v : One}
    (hF : ∀ i, oneFormEquiv _ (F q) (l (e i)).val = u ![i])
    (hG : ∀ i, oneFormEquiv _ (G q) (l (e i)).val = v ![i]) :
    (f).screen.pair F G q = ⟪u,v⟫_ℝ := by
  letI := tangent_finite 𝓘(ℝ,ℝ × Space) q
  have hp := A.setting.point_domain hz.1
  have he := A.setting.openLift_ortho hz.1 (A.setting.ortho (inside hz.1))
  rw [← (f).screen.trace_outer hp,(f).screen.trace_sum hp he,inner_one]
  simp only [Basis.map_apply,(f).screen.outer_apply,hF,hG]

private theorem v_entry (i : Fin 2) :
    oneFormEquiv _ ((f).v q) (l (e i)).val = A.setting.list A.v z ![i] := by
  have hh := A.setting.kappaBar_open hz.1 (e i)
  rw [Negative.kappaBar,Pi.sub_apply,map_sub,LinearMap.sub_apply,A.setting.kappa_open hz.1,
    Hodge.Geometry.kappaBar,Pi.sub_apply,map_sub,LinearMap.sub_apply] at hh
  rw [Hodge.Setting.list,Defect.one]
  exact sub_right_inj.mp hh

theorem w_entry (i : Fin 2) :
    oneFormEquiv _ ((f).screen.dP (f).tau q) (l (e i)).val = A.setting.list A.w z ![i] := by
  rw [Hodge.Setting.list,Defect.one,SmallFace.w,Hodge.Geometry.w,Hodge.Geometry.dP,
    BroadFace.Chart.dP_apply]
  exact A.setting.dP_interior hz.1 (f).phase.smooth_tau (g := A.tau)
    (fun y => A.setting.tau_open (z := (z.1,y)) hz.1) (e i)

theorem zetaDiff_pair :
    (f).screen.pair ((f).zetaBar - (f).zeta) ((f).screen.dP (f).tau) q =
      ⟪zetaDiff A z,A.setting.list A.w z⟫_ℝ := by
  refine pair_one A hz ?_ (w_entry A hz)
  intro i
  simp only [Negative.zetaBar,Pi.sub_apply,Pi.neg_apply,map_sub,map_neg,
    LinearMap.sub_apply,LinearMap.neg_apply,A.setting.kappaBar_open hz.1,
    A.setting.zeta_open hz.1,zetaDiff,PiLp.sub_apply,PiLp.neg_apply,Hodge.Setting.list,Defect.one]
  rfl

theorem quadratic_eq : (f).quadratic q = quadratic A z := by
  have hk (i : Fin 2) : oneFormEquiv _ ((f).kappa q) (l (e i)).val =
      A.setting.list A.setting.kappa z ![i] := by
    rw [Hodge.Setting.list,Defect.one,A.setting.kappa_open hz.1]
    rfl
  have ht (i : Fin 2) : oneFormEquiv _ ((f).zeta q) (l (e i)).val =
      A.setting.list A.setting.zeta z ![i] := by
    rw [Hodge.Setting.list,Defect.one,A.setting.zeta_open hz.1]
    rfl
  have ha (i : Fin 2) : oneFormEquiv _ (((f).kappa + (f).zeta) q) (l (e i)).val =
      (A.setting.list A.setting.kappa + A.setting.list A.setting.zeta) z ![i] := by
    rw [Pi.add_apply,map_add,LinearMap.add_apply,hk,ht,Pi.add_apply,PiLp.add_apply]
  rw [Negative.quadratic,ScreenField.normSq,pair_one A hz hk hk,pair_one A hz hk ht,
    pair_one A hz ha (v_entry A hz)]
  rfl

end Curvature.Optical.Bootstrap.Joint.Mass
