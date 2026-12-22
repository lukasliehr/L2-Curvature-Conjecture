import Curvature.Initial.RowFields.Basic
import Curvature.Initial.SelectedCartesian
import Curvature.Initial.SelectedTheta.Identity
import Curvature.Initial.AngularIncrement.Mixed

/-!
# Smooth geometry underlying the two Cartesian rows

The radial representatives and their spatial derivatives are restricted
back to the sphere. The result is joint smoothness at every position
and direction, with the original representatives on the whole exterior.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowRegular
open Angular (Sphere Space planeAt)
open StructuredSymbol (Pair)
open Coercivity (radial radial_unit)
open RowFields (regular)
open Sobolev (axis)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

theorem restrict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Space × Sphere → E}
    (hv : ∀ (x : Space) (w : Sphere), ContDiffAt ℝ ∞
      (fun p : Space × Space => v (p.1,radial p.2)) (x,w.val)) :
    ContMDiff I 𝓘(ℝ,E) ∞ v := by
  let L : Space × Sphere → Space × Space := fun z => (z.1,z.2.val)
  have hl : ContMDiff I 𝓘(ℝ,Space × Space) ∞ L :=
    contMDiff_fst.prodMk_space ((contMDiff_coe_sphere (n := 2)).comp contMDiff_snd)
  have he : v = AngularIncrement.extend v ∘ L := by
    funext z
    simp only [Function.comp_apply,AngularIncrement.extend,L,radial_unit]
  rw [he]
  exact fun z => (hv z.1 z.2).contMDiffAt.comp z (hl z)

theorem partial_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Space × Sphere → E} (hv : ContMDiff I 𝓘(ℝ,E) ∞ v) :
    ContMDiff I 𝓘(ℝ,Space →L[ℝ] E) ∞
      (fun z : Space × Sphere => fderiv ℝ (fun y => v (y,z.2)) z.1) :=
  restrict fun x w => SelectedCartesian.fst_smooth (AngularIncrement.smooth_extend hv x w)

variable (P : Pair)

theorem radial_log (w : Sphere) (x : Space) :
    ContDiffAt ℝ ∞ (fun p : Space × Space => P.G.logA (radial p.2) p.1) (x,w.val) :=
  (SelectedCartesian.radial_a (regular P) w x).log
    ((P.G.phase (radial w.val)).a_pos (mem_univ x)).ne'

theorem log_smooth :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun z : Space × Sphere => P.G.logA z.2 z.1) :=
  restrict fun x w => radial_log P w x

theorem normal_smooth :
    ContMDiff I 𝓘(ℝ,Space) ∞ (fun z : Space × Sphere => P.G.N z.2 z.1) :=
  restrict fun x w => SelectedCartesian.radial_N (regular P) w x

theorem project_smooth (i : Fin 3) :
    ContMDiff I 𝓘(ℝ,Space) ∞
      (fun z : Space × Sphere => (P.G.phase z.2).project z.1 (axis i)) :=
  restrict fun x w => SelectedCartesian.radial_project (regular P) w x (axis i)

theorem theta_smooth (i j : Fin 3) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun z : Space × Sphere =>
      P.G.theta z.2 z.1 (axis i) (axis j)) :=
  restrict fun x w => SelectedCartesian.radial_theta (regular P) w x (axis i) (axis j)

theorem dTheta_smooth (w : Sphere) : ContDiff ℝ ∞ (P.G.dTheta w) :=
  SelectedCartesian.dTheta_smooth (regular P) w

theorem connection_smooth :
    ContMDiff I 𝓘(ℝ,Space →L[ℝ] Space →L[ℝ] Space) ∞
      (fun z : Space × Sphere => P.G.metric.Γ z.1) :=
  (SelectedTheta.christoffel (regular P)).contMDiff.comp contMDiff_fst

theorem alpha_smooth :
    ContMDiff I 𝓘(ℝ,Space) ∞ (fun z : Space × Sphere => P.G.alpha z.2 z.1) :=
  ((partial_smooth (normal_smooth P)).clm_apply (normal_smooth P)).add
    (((connection_smooth P).clm_apply (normal_smooth P)).clm_apply (normal_smooth P))

theorem theta_exterior (w : Sphere) (x : Space) (hx : P.G.R₀ < ‖x‖) : P.G.theta w x = 0 :=
  P.G.theta_exterior w hx.le

theorem alpha_exterior (w : Sphere) (x : Space) (hx : P.G.R₀ < ‖x‖) : P.G.alpha w x = 0 :=
  P.G.alpha_exterior w hx.le

theorem log_exterior (w : Sphere) (x : Space) (hx : P.G.R₀ < ‖x‖) : P.G.logA w x = 0 := by
  change Real.log (P.G.a w x) = 0
  rw [P.G.a_exterior w hx.le,Real.log_one]

theorem theta_compact (w : Sphere) (i j : Fin 3) :
    HasCompactSupport (fun x => P.G.theta w x (axis i) (axis j)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space) P.G.R₀) ?_
  intro x hx
  refine mem_closedBall_zero_iff.mpr (le_of_not_gt fun h => hx ?_)
  simp only [theta_exterior P w x h,zero_apply]

end Curvature.Initial.RowRegular
