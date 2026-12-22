import Curvature.Initial.NormalizedPrefix
import Curvature.Initial.SpatialBounds

/-!
# Trial estimates on a normalized graph prefix

Definition `st:fd067-2:trial`. The ordinary supremum over closed
slices is `Continuity.leafSup`. The mixed norm uses Lebesgue time,
including its essential supremum convention at infinity. All fields
are computed with the same phase jets and the same rotated metric.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial
open Parabolic.Graph (Field Plane Label Ambient Φ normal)
open RicciCoordinates (Mat form)
open Continuity (times box Incoming Prefix area rho low high gradA Na meanExt
  projection scalarGrad covVector length frame norm₂)
open Local (rotate)

structure TrialPrefix (C ε : ℝ) (g₀ k₀ : Field) (Q : Mat 3) {S : WithTop ℝ}
    (u : Incoming (rotate Q g₀) (rotate Q k₀) S) (b d : ℝ) : Prop
    extends NormalizedPrefix C ε g₀ k₀ Q u b where
  size : 2 ≤ d
  low_le : low b toNormalizedPrefix.prefix.cap (rotate Q g₀) u.solution.f u.solution.dt ≤
    ENNReal.ofReal (d*ε)
  high_le : high b toNormalizedPrefix.prefix.cap (rotate Q g₀) u.solution.f u.solution.dt ≤
    ENNReal.ofReal (d^2*ε)

namespace TrialPrefix
variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Incoming (rotate Q g₀) (rotate Q k₀) S} (H : TrialPrefix C ε g₀ k₀ Q u b d)

include H

theorem «prefix» : Prefix b u.solution.f u.solution.dt := H.toNormalizedPrefix.prefix

theorem boot : Continuity.Bootstrap u ε d b :=
  H.toNormalizedPrefix.boot (one_le_two.trans H.size) H.low_le H.high_le

theorem positive : 0 < ε := H.prepared.positive_size

theorem constant : 1 ≤ C := H.prepared.constant

omit H in
theorem of_boot (h : NormalizedPrefix C ε g₀ k₀ Q u b) (hd : 2 ≤ d)
    (hb : Continuity.Bootstrap u ε d b) : TrialPrefix C ε g₀ k₀ Q u b d :=
  ⟨h,hd,hb.first,hb.second⟩

end TrialPrefix

namespace SpatialBounds

def lambda (b : ℝ) (g : Field) (f : Label → ℝ) : Measure Label :=
  (volume.restrict (box b)).withDensity (fun w => ENNReal.ofReal (rho g f w))

def mixed {E : Type*} [NormedAddCommGroup E] (b : ℝ) (g : Field) (f : Label → ℝ)
    (p r : ℝ≥0∞) (F : Label → E) :=
  eLpNorm (fun s => eLpNorm (fun y => F (s,y)) r (area g f s)) p (volume.restrict (times b))

theorem mixed_infty {E : Type*} [NormedAddCommGroup E] (b : ℝ) (g : Field) (f : Label → ℝ)
    (r : ℝ≥0∞) (F : Label → E) :
    mixed b g f ⊤ r F =
      essSup (fun s => eLpNorm (fun y => F (s,y)) r (area g f s)) (volume.restrict (times b)) := by
  simp only [mixed,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm,enorm_eq_self]

variable (c : ℝ) (g : Field) (f dt : Label → ℝ)

abbrev H := meanExt c g f dt
abbrev q := Na c g f dt

/-- The ambient extension of the tangential lapse covector. -/
def v (w : Label) := form (g (Φ f w)) (vSharp c g f dt w)

def Dq (w : Label) :
    Ambient →L[ℝ] ℝ :=
  form (g (Φ f w)) (projection g f w (scalarGrad c g f dt (q c g f dt) w))

def DH (w : Label) : Ambient →L[ℝ] ℝ :=
  form (g (Φ f w)) (projection g f w (scalarGrad c g f dt (H c g f dt) w))

def DHLength (w : Label) :=
  length (g (Φ f w)) (projection g f w (scalarGrad c g f dt (H c g f dt) w))

def Dv (w : Label) (X Y : Ambient) :=
  form (g (Φ f w)) (covVector c g f dt (vSharp c g f dt) w X) Y

def DvLength (w : Label) := norm₂ (g (Φ f w)) (Dv c g f dt w)

/-- The leaf Hessian is the covariant derivative of the projected
gradient with both arguments restricted to the tangent plane. -/
def D2a (w : Label) (X Y : Ambient) :=
  Dv c g f dt w (projection g f w X) (projection g f w Y)

def D2aLength (w : Label) := norm₂ (g (Φ f w)) (D2a c g f dt w)

end SpatialBounds
end Curvature.Initial
