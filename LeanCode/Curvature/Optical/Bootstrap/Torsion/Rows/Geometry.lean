import Curvature.Optical.Bootstrap.Torsion.Rows.Gradient
import Curvature.Optical.Bootstrap.Torsion.Rows.Maps
import Curvature.Optical.Bootstrap.GraphSource.Orientation
import Curvature.Optical.Bootstrap.GraphSource.Rows
import Curvature.Optical.Negative.Rows.Section

/-!
# Divergence and exterior derivative of the unweighted torsion

Step 1 of `st:fd112-2:torsion` uses the ordinary equations at an
interior point. The lifted positive frame has area entry +1 in
positions (0,1). The exterior derivative is the full alternating
difference, so it contributes one copy of the dual scalar.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Optical.Bootstrap.Torsion

open Sharp (X Cutoff openSlab)
open Sharp.Frame (SlabField)
open Angular (Space)
open Heat (Profiles)
open Massive.FaceTraces.Inputs (grad)
open Massive.Commutator (list_smooth)
open Massive.Correction.Bilinear (read_list second_list)
open Tensor (oneFormEquiv)
open BroadFace.Chart (dP)
open Hodge.Geometry (inside)
open NormalFoliation

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {z : PlaneEvent} (hz : z ∈ openSlab s)

local notation "q" => A.setting.point z (And.left hz)
local notation "f" => A.setting.d.interior
local notation "o" => A.setting.d.interiorOrientation A.setting.o
local notation "l" => A.setting.openLift z (And.left hz)
local notation "e" => A.setting.e (Prod.fst z) (Prod.snd z)
local notation "B₀" => finBasis ℝ (ℝ × Space)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def quadratic (z : PlaneEvent) : X :=
  forms (A.setting.list A.setting.χ z) (A.setting.list A.setting.χBar z) +
    square (A.setting.list A.setting.zeta z) (A.setting.list A.setting.zeta z)

def lapse (z : PlaneEvent) : X :=
  covectors (A.setting.list (dP A.setting.n) z) (A.setting.list A.setting.zeta z)

theorem quadratic_smooth : ContDiffOn ℝ ∞ (quadratic A) (Planar.strip s) := by
  have hc := list_smooth A.setting (CutTrace.chi_smooth A.setting)
  have hi := list_smooth A.setting A.incoming_smooth
  have ht := list_smooth A.setting A.setting.zeta_smooth
  exact ((forms.contDiff.comp_contDiffOn hc).clm_apply hi).add
    ((square.contDiff.comp_contDiffOn ht).clm_apply ht)

theorem lapse_smooth : ContDiffOn ℝ ∞ (lapse A) (Planar.strip s) := by
  have hd : ContDiffOn ℝ ∞ (A.setting.list (dP A.setting.n)) (Planar.strip s) := by
    refine (A.setting.n_smooth.smul (list_smooth A.setting A.v_smooth)).congr ?_
    intro z hz
    rw [Hodge.Setting.list,A.dP_eq hz,map_smul]
    rfl
  exact (covectors.contDiff.comp_contDiffOn hd).clm_apply
    (list_smooth A.setting A.setting.zeta_smooth)

private theorem list_one (F : SlabField 0 1) (i : Fin 2) :
    A.setting.list F z ![i] = oneFormEquiv X (F z) (e i) :=
  read_list A.setting F z i

private theorem list_two (F : SlabField 0 2) (i j : Fin 2) :
    A.setting.list F z ![i,j] = bilinear (F z) (e i) (e j) :=
  second_list A.setting F z i j

include hz

theorem divergence :
    (∑ i, grad A.setting (A.setting.list A.setting.zeta) z i ![i]) =
      A.mass z / 2 - A.setting.ρ z + quadratic A z 0 := by
  letI := tangent_finite 𝓘(ℝ,ℝ × Space) q
  have hp := A.setting.point_domain hz.1
  have he := A.setting.openLift_ortho hz.1 (A.setting.ortho (inside hz.1))
  have hd := (f).div_zeta B₀ hp
  rw [Negative.divZeta,(f).screen.trace_sum hp he,(f).screen.pair_sum hp he,
    (f).screenNorm_sq hp,ScreenField.normSq,← (f).screen.trace_outer hp,
    (f).screen.trace_sum hp he,A.setting.rho_interior hz.1] at hd
  simp only [Basis.map_apply,(f).screen.outer_apply,A.setting.zeta_open hz.1,
    gradient_entry A hz,A.setting.chi_open hz.1,A.setting.chiBar_open hz.1] at hd
  have hm : A.mass z = (f).mu q := A.mass_at hz
  simp only [hm,quadratic,PiLp.add_apply,forms_zero,square_zero,list_one,list_two]
  linarith only [hd]

theorem curl :
    grad A.setting (A.setting.list A.setting.zeta) z 0 ![1] -
      grad A.setting (A.setting.list A.setting.zeta) z 1 ![0] =
      CutTrace.sigma A.setting z + quadratic A z 1 := by
  letI := tangent_finite 𝓘(ℝ,ℝ × Space) q
  have hp := A.setting.point_domain hz.1
  have he := A.setting.openLift_ortho hz.1 (A.setting.ortho (inside hz.1))
  have hc := (f).curl_row o B₀ hp he (l (e 0)) (l (e 1))
  simp only [Negative.exteriorZeta,Basis.map_apply,A.setting.area_interior hz.1,
    show Bel.Null.J 0 1 = 1 from rfl,A.setting.sigma_interior hz.1,
    gradient_entry A hz,A.setting.chi_open hz.1,A.setting.chiBar_open hz.1] at hc
  simp only [quadratic,PiLp.add_apply,forms_one,square_one,list_two,Finset.sum_sub_distrib]
  linarith only [hc]

end Curvature.Optical.Bootstrap.Torsion
