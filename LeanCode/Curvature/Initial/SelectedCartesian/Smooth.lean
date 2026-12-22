import Curvature.Initial.SelectedCartesian.Arrays
import Curvature.Initial.SelectedRound.Mixed

/-!
# Spatial regularity of the first angular derivatives

Use the radial extension near the fixed unit vector. The angular
frame is held fixed throughout each spatial differentiation.
Both tangent projections of the second form are differentiated.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedCartesian
open Annulus (CutoffInput Parameters)
open Extension.Classical (Choices Setup)
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Γ grad form field)
open Sobolev (classicalGradient Gradient axis)
open PacketInput (H2real)
open DiagonalCaps (H1real)
open ForcedStrip (Low)
open Continuity (frame length dV)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open Manifold
open scoped Manifold
open Angular (planeAt)
open Coercivity (radial)
open AngularChain (d)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Ambient × Ambient → E} {z : Ambient × Ambient}

theorem fst_smooth (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun p : Ambient × Ambient => fderiv ℝ (fun x => f (x,p.2)) p.1) z := by
  apply ContDiffAt.fderiv (f := fun p : Ambient × Ambient => fun x => f (x,p.2))
    (g := Prod.fst) _ contDiffAt_fst (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))
  exact hf.comp (f := fun p : (Ambient × Ambient) × Ambient => (p.2,p.1.2)) (z,z.1)
    (contDiffAt_snd.prodMk contDiffAt_fst.snd)

theorem angular_smooth {w : Sphere} {x : Ambient} {J : Sphere → Ambient → E}
    (hf : ContDiffAt ℝ ∞ (fun p : Ambient × Ambient => J (radial p.2) p.1) (x,w.val))
    (v : planeAt w) : ContDiffAt ℝ ∞ (fun y => d (fun z => J z y) w v) x := by
  have hh : ContDiffAt ℝ ∞ (fun p : Ambient × Ambient =>
      fderiv ℝ (fun t => J (radial t) p.1) p.2) (x,w.val) := by
    apply ContDiffAt.fderiv (f := fun z : Ambient × Ambient => fun y => J (radial y) z.1)
      (g := Prod.snd) _ contDiffAt_snd (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))
    exact hf.comp (f := fun z : (Ambient × Ambient) × Ambient => (z.1.1,z.2)) ((x,w.val),w.val)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (hh.comp (f := fun y => (y,w.val)) x
    (contDiffAt_id.prodMk contDiffAt_const)).clm_apply (contDiffAt_const (c := v.val))

end

variable {g : Field} {u : Inversion.Seed} (r : Bounds.Regular g u) (w : Sphere) (x : Ambient)
local notation "R" => r.cartesian
local notation "J" => Ambient × Ambient
local notation "p₀" => (x,w.val)

theorem radial_metric :
    ContDiffAt ℝ ∞ (fun p : J => r.cartesian.dot p.1) p₀ :=
  ((contDiffOn_univ.mp (RicciCoordinates.field_regular r.metric.smooth.contDiffOn)).comp
    contDiff_fst).contDiffAt

theorem radial_grad :
    ContDiffAt ℝ ∞ (fun p : J => r.cartesian.grad (r.phase (radial p.2)).u p.1) p₀ := by
  have hb : ContDiffAt ℝ ∞ (fun z => (r.cartesian.dot z).inverse) x := by
    have hd : ContDiff ℝ ∞ r.cartesian.dot :=
      contDiffOn_univ.mp (RicciCoordinates.field_regular r.metric.smooth.contDiffOn)
    exact (r.cartesian.invertible (mem_univ x)).contDiffAt_map_inverse.comp x hd.contDiffAt
  have hi : ContDiffAt ℝ ∞ (fun p : J => (r.cartesian.dot p.1).inverse) p₀ :=
    hb.comp (f := Prod.fst) p₀ contDiffAt_fst
  exact hi.clm_apply (fst_smooth (SelectedRound.smooth_extension (r.smooth (x,w))))

theorem radial_a :
    ContDiffAt ℝ ∞ (fun p : J => r.a (radial p.2) p.1) p₀ := by
  have hp := r.cartesian.pos (mem_univ x) ((r.phase (radial w.val)).nonzero x (mem_univ x))
  have hg := radial_grad r w x
  exact ((((radial_metric r w x).clm_apply hg).clm_apply hg).sqrt hp.ne').inv
    (Real.sqrt_pos.mpr hp).ne'

theorem radial_N :
    ContDiffAt ℝ ∞ (fun p : J => r.N (radial p.2) p.1) p₀ :=
  (radial_a r w x).smul (radial_grad r w x)

theorem radial_project (v : Ambient) :
    ContDiffAt ℝ ∞ (fun p : J => r.project (radial p.2) p.1 v) p₀ := by
  have hn := radial_N r w x
  exact (contDiffAt_const (c := v)).sub
    ((((radial_metric r w x).clm_apply hn).clm_apply (contDiffAt_const (c := v))).smul hn)

theorem radial_theta (v z : Ambient) :
    ContDiffAt ℝ ∞ (fun p : J => r.theta (radial p.2) p.1 v z) p₀ := by
  have hd : Local.SmoothData g g := ⟨r.metric.smooth,r.metric.smooth,r.metric.positive,
    fun x => Matrix.isHermitian_iff_isSymm.mp (r.metric.positive x).isHermitian⟩
  have hc : ContDiffAt ℝ ∞ (fun p : J => r.cartesian.Γ p.1) p₀ :=
    ((contDiffOn_univ.mp hd.patch.chart.smooth_christoffel).comp contDiff_fst).contDiffAt
  have hn := radial_N r w x
  have hv := radial_project r w x v
  have hh := ((fst_smooth hn).clm_apply hv).add ((hc.clm_apply hv).clm_apply hn)
  exact ((radial_metric r w x).clm_apply hh).clm_apply (radial_project r w x z)

theorem da_smooth : ContDiff ℝ (∞:ℕ∞ω) (da r w) :=
  (contDiff_piLp 2).mpr fun i => contDiff_iff_contDiffAt.mpr fun y =>
    angular_smooth («J» := r.a) (radial_a r w y) (CapArea.frame w i)

theorem dN_smooth : ContDiff ℝ (∞:ℕ∞ω) (dN r w) := by
  have hh (y : Ambient) : ContDiffAt ℝ ∞ (fun p : J => (radial p.2).val) (y,w.val) := by
    have hu := ((contMDiff_coe_sphere (m := (∞:ℕ∞ω)) (n := 2)) (radial w.val)).comp w.val
      (Coercivity.radial_smooth w)
    have ht : ContDiffAt ℝ ∞ (fun z : Ambient => (radial z).val) w.val := hu.contDiffAt
    exact ht.comp (f := Prod.snd) (y,w.val) contDiffAt_snd
  refine (contDiff_piLp 2).mpr fun i => contDiff_iff_contDiffAt.mpr fun y => ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) i.2).contDiff.contDiffAt.comp y
    (angular_smooth («J» := fun z y => r.N z y - z.val)
      ((radial_N r w y).sub (hh y)) (CapArea.frame w i.1))

theorem dTheta_smooth : ContDiff ℝ (∞:ℕ∞ω) (dTheta r w) :=
  (contDiff_piLp 2).mpr fun i => contDiff_iff_contDiffAt.mpr fun y =>
    angular_smooth («J» := fun z y => r.theta z y (axis i.2.1) (axis i.2.2))
      (radial_theta r w y _ _) (CapArea.frame w i.1)

end Curvature.Initial.SelectedCartesian
