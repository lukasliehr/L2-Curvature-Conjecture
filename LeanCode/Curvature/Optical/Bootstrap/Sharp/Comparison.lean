import Curvature.Optical.Bootstrap.Sharp.Comparison.Tensor
import Curvature.Optical.Bootstrap.Sharp.Comparison.Heat

/-!
# Both conventions for the sharp decompositions

For `st:a16-sharp:main`, the same two Borel tensors realize the
parallel lists and the planar bounds. The cap comes from the
continuous time trace of the primitive, independently of any
exceptional values of its Borel representative.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.SharpEstimate

open Sharp (X Cutoff slab)
open Sharp.Frame (basis components ListSpace Slab)
open Heat (Profiles)
open Sobolev (Gradient)
open Resolvent (gradientWords gradientEnergy)
open Massive.EnergyProduct (restrict)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {q r : ℕ}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def CommonData (u : PlaneEvent → ListSpace (0+q)) : Prop :=
  ∃ (d : A.setting.EnergyData u) (b : A.planar.Bulk (decode A u)),
    EqOn (A.planar.entries b.dt) d.dt (Planar.strip s) ∧
    EqOn (A.planar.entries b.dx) (gradientWords (0+q) ∘ d.dx) (Planar.strip s) ∧
    EqOn b.value d.value (Icc 0 s) ∧
    (∀ x, b.initial x = (components (A.setting.e 0 x) 0 q).symm (d.value 0 x)) ∧
    b.traceSize = A.setting.capSize (d.value 0)

theorem common {u : PlaneEvent → ListSpace (0+q)} (hu : A.setting.energy u < ⊤) :
    CommonData A u := by
  obtain ⟨d,_⟩ := A.setting.energy_finite.mp hu
  exact ⟨d,planarData A d,fun _ hz => (planar_derivatives A d hz).1,
    fun _ hz => (planar_derivatives A d hz).2,planar_value A d,planar_initial A d,planar_cap A d⟩

local notation "N" => (0+r)
local notation "W" => Gradient 2 (ListSpace (0+r))
local notation "S" => A.planar.toSlab A.coordinates.density

structure Agreement (F : PlaneEvent → ListSpace N) (P G : PlaneEvent → W) : Prop where
  primitive : Sharp.Interface.Borel (Slab.field (T := s) (physical A P))
  error : Sharp.Interface.Borel (Slab.field (T := s) (physical A G))
  primitive_coordinates : StronglyMeasurable (fun z => components basis 0 (r+1) (physical A P z))
  error_coordinates : StronglyMeasurable (fun z => components basis 0 (r+1) (physical A G z))
  primitive_list : EqOn (A.planar.entries (physical A P)) (gradientWords N ∘ P) (Planar.strip s)
  error_list : EqOn (A.planar.entries (physical A G)) (gradientWords N ∘ G) (Planar.strip s)
  mem : MemLp (A.planar.entries (physical A G)) 2 (slab s)
  equation : Planar.WeakTime s A.planar.B (physical A P)
    (physical A (Resolvent.gradient A F) - physical A G)
  derivatives : CommonData A (q := r+1) (gradientWords N ∘ P)
  energy : A.planar.energy (physical A P) = gradientEnergy A P
  heat : Planar.Bands.P₂ p S (physical A G) = A.comparison.P0 p (restrict s (gradientWords N ∘ G))

theorem comparison {F : PlaneEvent → ListSpace N} {P G : PlaneEvent → W}
    (d : Joint.Decomposition A F P G) (h : Joint.sizeOnFace A P G < ⊤) :
    Agreement A F P G := by
  have hp : gradientEnergy A P < ⊤ := (ENNReal.add_lt_top.mp h).1
  have hg := words_mem d.mem
  exact ⟨physical_borel A d.primitive,physical_borel A d.error,
    physical_strong A d.primitive,physical_strong A d.error,
    physical_entries A P,physical_entries A G,decode_mem A (q := r+1) hg,
    physical_time A d,common A (q := r+1) hp,energy_eq A (q := r+1) hp,
    heat_eq A (q := r+1) ((gradientWords N).continuous.comp_stronglyMeasurable d.error) hg⟩

end Curvature.Optical.Bootstrap.SharpEstimate
