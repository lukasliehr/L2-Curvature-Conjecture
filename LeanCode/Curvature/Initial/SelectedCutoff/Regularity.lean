import Curvature.Initial.SelectedAngular.Basic
import Curvature.Initial.StripSelection.Joint

/-!
# Smoothness and fixed-position arc derivatives of the cutoff

For `st:initial-bounds:selected-phase:angular`, use the joint strip
on the common open ball and the affine phase beyond the closed
cutoff support. The angular derivative is always taken at a fixed
Cartesian point.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SelectedCutoff
open Parabolic.Graph (Field Ambient Label Plane)
open Angular (Sphere)
open ForcedStrip (Phase S2 Direction JointRegular)
open Strip (Uniform)
open StripSelection (Frame phase ball_subset s2)
open CutoffData (R)
open SelectedAngular (jet ArcBounds Seed)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {e D CL CG : ℝ} {g k : Field}
    {F : Phase} {w : Sphere} {x : Ambient}

local notation "A" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

theorem regular_R (h : S2 F) : JointRegular F (fun w x => R F (x,w)) := by
  intro w x hx
  obtain ⟨O,v,ho,hxO,hv,he⟩ := h.local_u w x hx
  refine ⟨O,fun y => v y - ⟪y.1,y.2⟫,ho,hxO,
    hv.sub ((contDiff_fst.inner ℝ contDiff_snd).contDiffOn),?_⟩
  intro z y hy hO
  exact congrArg (· - ⟪y,z.val⟫) (he (y,z) hy hO).symm

theorem smooth_R (h : S2 F) (hx : x ∈ F.inside w) :
    ContDiffAt ℝ ∞ (fun y => R F (y,w)) x := by
  obtain ⟨O,v,ho,hm,hv,he⟩ := (regular_R h).restrict w x hx.1
  refine (hv.contDiffAt (ho.mem_nhds hm)).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hm,(F.open_inside w).mem_nhds hx] with y hy hy'
  exact (he ⟨hy,hy'.1⟩).symm

theorem smooth_jet (h : S2 F) (d : Direction w) (i : ℕ) (hx : x ∈ F.inside w) :
    ContDiffAt ℝ ∞ (jet (R F) w d i) x := by
  obtain ⟨O,v,ho,hm,hv,he⟩ := regular_R h w x hx.1
  have ha := ForcedStrip.Cap.smooth_arcJet d ho hv i
  have hm' := (ForcedStrip.Cap.open_section w ho).mem_nhds hm
  refine (ha.contDiffAt hm').congr_of_eventuallyEq ?_
  filter_upwards [hm',(F.open_inside w).mem_nhds hx] with y hy hy'
  exact (ForcedStrip.Cap.interior_jet d h ho he i hy' hy).symm

variable (U : Uniform e D CL CG g k) (B : Frame) (a : CutoffData.Spatial)
local notation "G" => phase U B

theorem formula (z : Ambient × Sphere) :
    CutoffData.U a G z = Inversion.flat z + a.φ z.1 * R G z :=
  CutoffData.U_formula a G (ball_subset U B z.2) z.1

theorem deviation (z : Ambient × Sphere) :
    Bounds.deviation (CutoffData.U a G) z = a.φ z.1 * R G z := by
  rw [Bounds.deviation,Pi.sub_apply,formula,add_sub_cancel_left]

theorem smooth : ContMDiff A 𝓘(ℝ,ℝ) ∞ (CutoffData.U a G) := by
  rintro ⟨x,w⟩
  by_cases hx : ‖x‖ < 7/4
  · have hin : (x,w) ∈ (G).interiorSet := ball_subset U B w (mem_ball_zero_iff.mpr hx)
    have h := (s2 U B).smooth_joint.contMDiffAt ((s2 U B).open_interior.mem_nhds hin)
    have hf := Inversion.flat_smooth_phase (x,w)
    have hc : ContMDiff A 𝓘(ℝ,ℝ) ∞ (fun z : Ambient × Sphere => a.φ z.1) :=
      a.smooth.contMDiff.comp contMDiff_fst
    exact (hf.add ((hc (x,w)).mul (h.sub hf))).congr_of_eventuallyEq
      (.of_forall (formula U B a))
  have hs : (3:ℝ)/2 < ‖x‖ := by linarith
  refine (Inversion.flat_smooth_phase (x,w)).congr_of_eventuallyEq ?_
  filter_upwards [(show Continuous (fun z : Ambient × Sphere => ‖z.1‖) from continuous_fst.norm).continuousAt.eventually
    (lt_mem_nhds hs)] with z hz
  exact CutoffData.U_exterior a G (w := z.2) (x := z.1) (le_of_lt hz)

theorem jet_mul (w : Sphere) (d : Direction w) (i : ℕ) :
    jet (Bounds.deviation (CutoffData.U a G)) w d i =
      (fun x => a.φ x * jet (R G) w d i x) := by
  funext x
  simp only [jet,deviation,iteratedDeriv_const_mul_field]

end Curvature.Initial.SelectedCutoff
