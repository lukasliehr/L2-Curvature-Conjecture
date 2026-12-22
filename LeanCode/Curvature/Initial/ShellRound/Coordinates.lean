import Curvature.Initial.ShellRound.Smooth
import Curvature.Initial.ShellAngular.Chain

/-!
# Round coordinates of the radial extension

Near the chosen base point the two-coordinate projection of the
radial extension lies in the same hemisphere chart. Its first
two derivatives on the unit sphere have common finite bounds.
-/

open Filter Metric Set Manifold
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Initial.ShellRound
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Label Plane)
open Local.Rotation (Index)
open RotationCharts (Q coords)
open Strip (Uniform)
open StripSelection (Frame phase)
open SelectedAngular (Seed)
open CutoffData (R)
open InverseJets (Source Target Letter Restricted coordinates arguments xAxis parameterAxis)
open ShellAngular (family)
open OverlapCylinder (shell center)
open Sobolev (axis directional)
open ShellInverse (angle rep)
open CapArea (frame)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {V : Seed} {w : Sphere} {x : Ambient} {j l : ℕ}

open Coercivity (radial radial_smooth radial_unit)
open ShellAngular (dd)
open Local.Rotation (patch project)

def coord (i : Index) (y : Ambient) : Plane := project i (radial y).val

theorem coord_smooth (i : Index) (w : Sphere) :
    ContDiffAt ℝ ∞ (coord i) w.val := by
  have hh : ContMDiffAt 𝓘(ℝ,Ambient) 𝓘(ℝ,Ambient) ∞
      (fun y => (radial y).val) w.val :=
    (contMDiff_coe_sphere (n := 2) (m := ∞) _).comp w.val (radial_smooth w)
  exact (Local.Rotation.project_smooth i).contDiffAt.comp w.val hh.contDiffAt

theorem coord_value (i : Index) (w : Sphere) :
    coord i w.val = project i w.val := by rw [coord,radial_unit]

theorem chart_germ (V : Seed) (x : Ambient) (i : Index) (hw : w ∈ patch 0 i) :
    Coercivity.ext (fun z => V (x,z)) =ᶠ[𝓝 w.val]
      rep V i ∘ fun z => (x,coord i z) := by
  have hs : radial w.val ∈ patch 0 i := by rwa [radial_unit]
  filter_upwards [(radial_smooth w).continuousAt.eventually
    ((Local.Rotation.open_patch 0 i).mem_nhds hs)] with z hz
  change V (x,radial z) = V (x,angle i (project i (radial z).val))
  rw [ShellInverse.angle_project i hz]

private theorem uniform :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (i : Index) (w : Sphere),
      ‖fderiv ℝ (coord i) w.val‖ ≤ C ∧
        ∀ v e : Sphere, ‖dd (coord i) w.val v.val e.val‖ ≤ C := by
  have hh (i : Index) : ∃ C : ℝ, 1 ≤ C ∧ ∀ w : Sphere,
      ‖fderiv ℝ (coord i) w.val‖ ≤ C ∧
        ∀ v e : Sphere, ‖dd (coord i) w.val v.val e.val‖ ≤ C := by
    have hc : ContinuousOn (fderiv ℝ (coord i)) (sphere (0:Ambient) 1) :=
      fun x hx => ((coord_smooth i (⟨x,hx⟩ : Sphere)).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
    have hd : Continuous (fun w : Sphere => dd (coord i) w.val) :=
      continuous_iff_continuousAt.mpr fun w => (((coord_smooth i w).fderiv_right
        (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuousAt.comp
          continuous_subtype_val.continuousAt
    have ht : Continuous (fun p : Sphere × Sphere × Sphere =>
        dd (coord i) p.1.val p.2.1.val p.2.2.val) :=
      ((hd.comp continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd.fst)).clm_apply
        (continuous_subtype_val.comp continuous_snd.snd)
    obtain ⟨A,hA⟩ := (isCompact_sphere (0:Ambient) 1).exists_bound_of_continuousOn hc
    obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn ht.continuousOn
    exact ⟨max 1 (max A B),le_max_left ..,fun w => ⟨(hA w.val w.property).trans
      ((le_max_left ..).trans (le_max_right ..)),fun v e => (hB (w,v,e) trivial).trans
      ((le_max_right ..).trans (le_max_right ..))⟩⟩
  choose C hc he using hh
  have hn (i : Index) (_ : i ∈ Finset.univ) : 0 ≤ C i := zero_le_one.trans (hc i)
  have hk (i : Index) : C i ≤ 1 + ∑ j, C j :=
    (Finset.single_le_sum hn (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  exact ⟨1 + ∑ i, C i,le_add_of_nonneg_right (Finset.sum_nonneg hn),fun i w =>
    ⟨(he i w).1.trans (hk i),fun v e => ((he i w).2 v e).trans (hk i)⟩⟩

def scale := uniform.choose

theorem scale_one : 1 ≤ scale := uniform.choose_spec.1

def first (i : Index) (w : Sphere) (a : Fin 2) :=
  fderiv ℝ (coord i) w.val (frame w a).val

def second (i : Index) (w : Sphere) (a b : Fin 2) :=
  dd (coord i) w.val (frame w a).val (frame w b).val

theorem norm_frame (w : Sphere) (a : Fin 2) : ‖(frame w a).val‖ = 1 :=
  (frame w).norm_eq_one a

theorem first_le (i : Index) (w : Sphere) (a : Fin 2) :
    ‖first i w a‖ ≤ scale := by
  have he := (uniform.choose_spec.2 i w).1
  simpa only [first,scale,norm_frame,mul_one] using
    (fderiv ℝ (coord i) w.val).le_of_opNorm_le he (frame w a).val

theorem second_le (i : Index) (w : Sphere) (a b : Fin 2) :
    ‖second i w a b‖ ≤ scale := by
  have hf (a : Fin 2) : (frame w a).val ∈ sphere (0:Ambient) 1 := by
    rw [mem_sphere,dist_zero_right,norm_frame]
  exact (uniform.choose_spec.2 i w).2 ⟨_,hf a⟩ ⟨_,hf b⟩

end Curvature.Initial.ShellRound
