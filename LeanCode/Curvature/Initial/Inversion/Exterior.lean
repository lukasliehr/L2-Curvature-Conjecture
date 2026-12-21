import Curvature.Initial.Inversion.Annulus.Multiplier
import Curvature.Initial.Inversion.Classes
import Curvature.Fourier.Normalization.Integral
import Curvature.Fourier.Normalization.Gradient

/-!
# The annular position at infinity

Definition 67.1 (`st:initial-inversion:setting`). Both branches
use the same inverse transform in the exterior. Equality of their
continuous representatives holds everywhere for the flat phase.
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

open Fourier.Normalization (inverse_integral inverse_one representative frequency)

abbrev Inputs := Dstar × Dstar

def sumInput : Inputs →ₗ[ℂ] Dstar :=
  radius.symm.toLinearMap.comp (LinearMap.fst ℂ Dstar Dstar + LinearMap.snd ℂ Dstar Dstar)

theorem sumInput_eq (h : Inputs) :
    sumInput h = radius.symm h.1 + radius.symm h.2 := map_add radius.symm h.1 h.2

theorem sumInput_ae (h : Inputs) :
    ⇑(sumInput h).val =ᵐ[volume] fun ξ => ‖ξ‖⁻¹ • (h.1.val ξ + h.2.val ξ) :=
  (inverse_ae (h.1+h.2)).trans
    ((Lp.coeFn_add h.1.val h.2.val).mono fun ξ he => congrArg (‖ξ‖⁻¹ • ·) he)

def flatValue (h : Dstar) := representative 1 (⇑h.val)

theorem flat_integral (h : Dstar) :
    Continuous (flatValue h) ∧ ⇑(frequency.symm h.val) =ᵐ[volume] flatValue h := by
  obtain ⟨hc,he⟩ := inverse_integral (integrable h) (Lp.memLp h.val)
  rw [Lp.toLp_coeFn] at he
  exact ⟨hc,he⟩

theorem flat_add (h k : Dstar) : flatValue (h+k) = flatValue h + flatValue k := by
  refine Measure.eq_of_ae_eq (μ := volume) ?_ (flat_integral (h+k)).1
    ((flat_integral h).1.add (flat_integral k).1)
  apply (flat_integral (h+k)).2.symm.trans
  change ⇑(frequency.symm (h.val + k.val)) =ᵐ[volume] _
  rw [map_add]
  exact (Lp.coeFn_add _ _).trans ((flat_integral h).2.add (flat_integral k).2)

theorem flat_one (h : Dstar) :
    ∃ V : First, Hs.physical zero_le_one V = frequency.symm h.val ∧
      ⇑(Hs.physical zero_le_one V) =ᵐ[volume] flatValue h := by
  obtain ⟨V,hV⟩ := (inverse_one h.val).mpr (radius_mem h)
  exact ⟨V,hV,by rw [hV]; exact (flat_integral h).2⟩

theorem position_of_exterior {v : Domain 3 → ℂ} {R : ℝ} (h : Inputs)
    (hv : ContDiff ℝ ∞ v) (hs : ContDiff ℝ ∞ (flatValue (sumInput h)))
    (he : ∀ x, R ≤ ‖x‖ →
      v x = flatValue (radius.symm h.1) x + flatValue (radius.symm h.2) x) :
    ∃ u : First, ⇑(Hs.physical zero_le_one u) =ᵐ[volume] v := by
  obtain ⟨V,_,hV⟩ := flat_one (sumInput h)
  apply Classes.correction hv hs (R := R) _ hV
  intro x hx
  rw [he x hx,sumInput_eq,flat_add,Pi.add_apply]

end Curvature.Initial.Inversion
