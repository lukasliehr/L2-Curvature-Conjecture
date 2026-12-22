import Curvature.Initial.Cap.Outer.Cutoff

/-!
# Round and spatial interpretation of the masks

Lemma `st:fd096-3:outer-integrals`. The round slots are evaluated
in any orthonormal frame. First take angular derivatives at fixed
spatial point and then spatial derivatives at fixed direction.
The angular comparison in V differentiates the difference itself.
-/

open Filter MeasureTheory Set
open scoped Matrix.Norms.Frobenius ContDiff Topology Real
noncomputable section

namespace Curvature.Initial.Cap.Outer
open Parabolic.Graph (Field)
open Sobolev (directional axis)
open Angular (Sphere)
open RicciCoordinates (Mat)
open CapArea (Frame)
open Inversion (Seed)
open Coercivity (radial radial_unit)

def restriction (f : Pair → Output) (a : Tag) (z : X × Sphere) := f (z.1,z.2.val) a

def Homogeneous (f : Pair → Output) := ∀ z ∈ Ω, f z = f (z.1,(radial z.2).val)

theorem Phase.homogeneous {u : Seed} {D η : ℝ} (h : Phase D η u) (G k : Field) :
    Homogeneous (actual G k u) :=
  fun _ hz => congrArg State.output (h.state_radial G k hz)

theorem reference_homogeneous (M : Mat 3) : Homogeneous (reference M) := by
  intro z _
  simp [reference,model,omegaVec]

theorem reference_lapse (z : X × Sphere) : restriction (reference 1) lapse z = 1 := by
  simp only [restriction,reference,Function.comp_apply,model,omegaVec,radial_unit]
  exact (State.constant_flat (norm_eq_of_mem_sphere z.2)).1

theorem reference_normal (i : I) (z : X × Sphere) :
    restriction (reference 1) (normal i) z = z.2.val i := by
  simp only [restriction,reference,Function.comp_apply,model,omegaVec,radial_unit]
  exact congrArg (fun v : X => v i) (State.constant_flat (norm_eq_of_mem_sphere z.2)).2

variable {f : Pair → Output} {w : Sphere}
    (hf : ContDiffOn ℝ ∞ f Ω) (hr : Homogeneous f)

include hf hr

theorem round_read (b : Frame w) (r : Row) (x : X) (s : List I) (t : List J)
    (he : slots r.2 = spaceList s ++ angleList t) :
    read b f r x = directional (s.map axis) (angular b (restriction f r.1) t) x := by
  have ha := smooth_component hf r.1
  rw [read_component hf,he,spatial_test ha]
  have hh (y : X) : test b (angleList t) (component f r.1) (y,w.val) =
      angular b (restriction f r.1) t y := by
    rw [angle_test ha]
    have hg : (fun v => component f r.1 (y,v)) =ᶠ[𝓝 w.val]
        (fun v => restriction f r.1 (y,radial v)) := by
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
        (show w.val ∈ ({0} : Set X)ᶜ from ne_zero_of_mem_unit_sphere w)] with v hv
      exact congrFun (hr (y,v) hv) r.1
    exact (Sobolev.directional_congr hg _).eq_of_nhds
  rw [funext hh]

theorem round_H (b : Frame w) (a : Tag) (i j : J) (x : X) :
    angular b (restriction f a) [i,j] x =
      AngularChain.H (fun v => restriction f a (x,v)) w (b i) (b j) := by
  have ha : ContDiffAt ℝ ∞ (fun v => component f a (x,v)) w.val :=
    ((smooth_component hf a).contDiffAt (opened.mem_nhds (mem x w))).comp w.val
      (contDiffAt_const.prodMk contDiffAt_id)
  have he : (fun v => restriction f a (x,v)) ∘ radial =ᶠ[𝓝 w.val]
      (fun v => component f a (x,v)) := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
      (show w.val ∈ ({0} : Set X)ᶜ from ne_zero_of_mem_unit_sphere w)] with v hv
    exact congrFun (hr (x,v) hv).symm a
  exact angular_two (ha.congr_of_eventuallyEq he) _ _

theorem V_entry (b : Frame w) (r : Row) (x : X) (hv : inV r = true)
    (t : List J) (he : slots r.2 = angleList t) :
    V b f x r = angular b (restriction f r.1 - restriction (reference 1) r.1) t x := by
  let g := fun z => f z - reference 1 z
  have hh : Homogeneous g := by
    intro z hz
    unfold g
    rw [← hr z hz,← reference_homogeneous 1 z hz]
  have hd : read b g r x = read b f r x - read b (reference 1) r x :=
    congrFun (sub hf (reference_smooth admissible_one) ((slots r.2).map (direction b)) (mem x w)) r.1
  rw [V,PiLp.toLp_apply,if_pos hv,← hd]
  exact round_read (hf.sub (reference_smooth admissible_one)) hh b r x [] t he

theorem F_entry (b : Frame w) (r : Row) (x : X) (hv : inF r = true)
    (s : List I) (t : List J) (he : slots r.2 = spaceList s ++ angleList t) :
    F b f x r = directional (s.map axis) (angular b (restriction f r.1) t) x := by
  rw [F,PiLp.toLp_apply,if_pos hv]
  exact round_read hf hr b r x s t he

end Curvature.Initial.Cap.Outer
