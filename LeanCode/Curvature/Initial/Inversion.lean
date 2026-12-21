import Curvature.Initial.Inversion.Branches
import Curvature.Initial.Inversion.Integrals
import Curvature.Initial.Inversion.Annulus
import Curvature.Initial.Inversion.Metric

/-!
# Physical amplitudes and the initial data map

Definition 67.1 (`st:initial-inversion:setting`). Both input classes
are supported in compact annuli. The position agrees outside the
given radius with the smooth inverse integral of their sum divided
by the frequency radius. Only the background metric is flat there.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Initial.Inversion
open FIO (Scalar)
open FIO.Homogeneous (Dot First includeH1 includeH1_value)
open Sobolev (Hs L2Class Domain)
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

open Parabolic.Graph (Field)
open Optical.NormalData (plus minus)
variable {g gbar : Field} {u : Seed} {R₀ : ℝ} (D : Data g gbar u R₀)

theorem position_smooth (h : Inputs) : ContDiff ℝ ∞ (position D h) := by
  rw [position_formula]
  exact (M_smooth D plus _).add (M_smooth D minus _)

theorem position_one (h : Inputs) :
    ∃ V : First, ⇑(Hs.physical zero_le_one V) =ᵐ[volume] position D h := by
  obtain ⟨V,_,hV⟩ := flat_one (sumInput h)
  exact Classes.correction (position_smooth D h) (flat_smooth _) (fun _ hx => exterior D h hx) hV

def positionClass : Inputs →ₗ[ℂ] First :=
  Classes.linear (position D) (position_one D)

theorem position_ae (h : Inputs) :
    ⇑(Hs.physical zero_le_one (positionClass D h)) =ᵐ[volume] position D h :=
  Classes.linear_value (position D) (position_one D) h

theorem position_energy (h : Inputs) :
    ⇑(Classes.energy (positionClass D h)).value =ᵐ[volume] position D h ∧
    MemLp (position D h) 6 volume :=
  Classes.energy_value (position_ae D h)

theorem row_smooth (h : Inputs) : ContDiff ℝ ∞ (physicalRow D h) := by
  rw [physical_formula]
  exact (Q_smooth D plus _).sub (Q_smooth D minus _)

def smoothRow : Inputs →ₗ[ℂ] smoothSpace :=
  (physicalRow D).codRestrict smoothSpace (row_smooth D)

/-- The first coordinate is an L² class, the second is a smooth function. -/
def initial : Inputs →ₗ[ℂ] (Scalar × smoothSpace) :=
  Rows.data (positionClass D) (smoothRow D)

theorem initial_formula (h : Inputs) :
    (initial D h).1 = FIO.Homogeneous.absolute (Classes.energy (positionClass D h)) ∧
    (initial D h).2.val = Q D plus h.1 - Q D minus h.2 := ⟨rfl,rfl⟩

theorem initial_position (h : Inputs) :
    (⇑(FIO.frequency (initial D h).1) =ᵐ[volume] fun ξ => ‖ξ‖ • FIO.frequency
      (Hs.physical zero_le_one (positionClass D h)) ξ) ∧
    ‖(initial D h).1‖ = ‖(Classes.energy (positionClass D h)).gradient‖ :=
  ⟨Rows.frequency (positionClass D) h,Rows.norm (positionClass D) h⟩

/-- The subspace on which the second row has an L² realization. -/
def domain : Submodule ℂ Inputs := Rows.domain (smoothRow D)

theorem domain_iff (h : Inputs) :
    h ∈ domain D ↔ MemLp (fun x => Q D plus h.1 x - Q D minus h.2 x) 2 volume :=
  Iff.rfl

def dataMap : domain D →ₗ[ℂ] Y₀ := Rows.realize (smoothRow D) (positionClass D)

theorem dataMap_eq (h : domain D) :
    dataMap D h 0 = (initial D h.val).1 ∧
    ⇑(dataMap D h 1) =ᵐ[volume] (initial D h.val).2.val :=
  Rows.realize_eq _ _ _

end Curvature.Initial.Inversion
