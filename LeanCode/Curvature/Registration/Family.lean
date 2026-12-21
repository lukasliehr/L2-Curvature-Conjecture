import Curvature.Registration.Family.Member
import Curvature.Registration.Family.Geometry
import Curvature.Registration.Family.Cylinder.Comparison

/-!
# Registered comparison families

Definition 125.5 (`st:fm188-1:family`). The independent constants are
kept separate from the choices in the existence theorem. A single
signed input supplies the cap, phases, coefficients and frame for
each member. The family uses the given normal transport on the full
physical leaves with the original inclusions.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family

open Harmonic (X)
open Extension.Classical (Choices Setup)

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ}
    (W : StripWindow K v₀) (F : FamilyConstants) (A : SignedReference s cStar Cext M η)

abbrev Base.Configuration {W : StripWindow K v₀} {F : FamilyConstants}
    {A : SignedReference s cStar Cext M η} (I : Base W F A) := Comparison I.cap.B I.G I.size

set_option maxHeartbeats 800000 in
structure Registered (ι : Type*) where
  I : ι → Base W F A
  overlap : Overlap I
  comparison : ∀ i, (I i).Configuration

namespace Registered

variable {W F A} {ι : Type*} (P : Registered W F A ι)

include P in
theorem index : Countable ι := P.overlap.countable

include P in
theorem length (i : ι) : F.C * ((W.b.val-W.a.val)/W.r) ∈ Ioc (0:ℝ) (1/4) :=
  (P.I i).G.length

theorem terminal_inverse (i : ι) {x : X} (hx : x ∈ ball (0:X) F.R₂) :
    let Z := P.I i
    (Z.G.Φ (0,x)).val = (Z.y.symm ((4:ℝ) • x)).val := by
  intro Z
  exact (Z.G.terminal x (mem_ball_zero_iff.mp hx)).symm.trans (congrArg Subtype.val
    (Z.cap.evaluate x))

theorem cylinder_region (i : ι) :
    ((P.comparison i).setting.region).Ω = (P.I i).G.Ω :=
  region_eq _ _ _

end Registered
end Curvature.Registration.Family
