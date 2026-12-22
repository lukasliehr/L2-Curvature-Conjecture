import Curvature.Initial.StripSelection.Moving
import Curvature.Initial.StripSelection.Spatial

/-!
# Joint smoothness in position and angle

The six open charts glue on the joint interior. The local
inverse theorem for the continued family supplies an ambient
extension through both boundary leaves on each chart.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

open scoped Manifold
namespace Curvature.Initial.StripSelection
open Parabolic.Graph (Field Ambient Label Plane Φ strip)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open ForcedStrip (Phase S2)
open Continuity (times box Incoming)
open Extension.Classical (Setup Matrix3)
open Sobolev (axis)
open Local (rotate)
open Strip (Uniform Directional)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {e D CL CG : ℝ} {g k : Field}
open Local.Rotation (Index chartDomain project project_smooth)
open Local.RotationCover (small)
open Strip.Charts (closed strict)
open Parabolic.Graph (vertical horizontal)
open Continuity (region)

variable (U : Uniform e D CL CG g k) (B : Frame)
variable {i : Index} {w : Sphere} {x : Ambient}

theorem open_interior : IsOpen (phase U B).interiorSet := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨x,w⟩ hx
  obtain ⟨i,hi⟩ := small.cover w
  have hc : Continuous (fun z : Ambient × Sphere => (z.1,project i z.2.val)) :=
    continuous_fst.prodMk ((project_smooth i).continuous.comp
      (continuous_subtype_val.comp continuous_snd))
  have hs := (strict_iff U B hi x).mpr hx
  refine mem_of_superset (((small.open_set i).preimage continuous_snd |>.inter
    ((Strip.Charts.open_strict (family U i)).preimage hc)).mem_nhds
      (show (x,w) ∈ _ from ⟨hi,hs⟩)) ?_
  exact fun z hz => (strict_iff U B hz.1 z.1).mp hz.2

theorem local_u (w : Sphere) (x : Ambient) (hx : x ∈ (phase U B).S w) :
    (phase U B).LocalAt w x := by
  obtain ⟨i,hi⟩ := small.cover w
  obtain ⟨O,ho,hm,hs⟩ := Strip.Charts.inverse_neighbourhood (family U i)
    ((closed_iff U B hi x).mpr hx)
  exact (phase U B).local_of_chart (c := i) (small.open_set i) hi ho hm hs
    (fun p hp hw _ => inverse_eq U B hw hp)

theorem s2 : S2 (phase U B) := ⟨open_interior U B,local_u U B,regular U B⟩

theorem smooth_joint :
    ContMDiffOn (𝓘(ℝ,Ambient).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞
      (phase U B).u (phase U B).interiorSet := (s2 U B).smooth_joint

end Curvature.Initial.StripSelection
