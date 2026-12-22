import Curvature.Initial.ForcedStrip.Cap.Variation
import Curvature.Initial.ForcedStrip.Finiteness
import Curvature.Initial.MeasurableScale

/-!
# Rapid decay on one closed graph

The norms are taken in the original axes, with the angular
derivatives at fixed spatial points. A word includes the time
direction as well as both spatial directions. The weight exponent
is real and need not be an integer.
-/

open Filter Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.AngularDecay
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (times box)
open ForcedStrip (Phase Direction S2 Regular JointRegular AmbientTensor)
open Sobolev (axis)
open RicciCoordinates (Mat form field)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {F : Phase} {g k : Field} {w : Sphere} {d : Direction w}
variable {V E G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

open MeasurableScale (Word jet direction)
open ForcedStrip.Phase (firstRemainder secondRemainder)

structure Rapid (F : Phase) (w : Sphere) (A : Ambient → V) : Prop where
  smooth : ContDiffOn ℝ ∞ (A ∘ F.X w) (box 2)
  bound : ∀ l : Word, ∀ L : ℝ, 0 ≤ L → ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ box 2,
    ‖jet 2 (A ∘ F.X w) l z‖ ≤ C * power (-L) z.2

namespace Rapid
variable {A : Ambient → V} (h : Rapid F w A)
include h

theorem data : MeasurableScale.Data 2 (A ∘ F.X w) :=
  ⟨by norm_num,le_rfl,h.smooth,fun l => h.bound l 2 (by norm_num)⟩

theorem jet_linear (L : V →L[ℝ] E) (l : Word) (z : Label) (hz : z ∈ box 2) :
    jet 2 ((L ∘ A) ∘ F.X w) l z = L (jet 2 (A ∘ F.X w) l z) := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih =>
    have hu := Continuity.box_unique (show (-2:ℝ) < 2 by norm_num) z hz
    have hh := ((h.data.regular l).differentiableOn (by simp) z hz).hasFDerivWithinAt
    have he := L.hasFDerivAt.comp_hasFDerivWithinAt z hh
    have hv := he.congr (fun z hz => ih z hz) (ih z hz)
    exact DFunLike.congr_fun (hv.fderivWithin hu) (direction i)

theorem linear (L : V →L[ℝ] E) : Rapid F w (L ∘ A) := by
  refine ⟨L.contDiff.comp_contDiffOn h.smooth,fun l p hp => ?_⟩
  obtain ⟨C,hC,he⟩ := h.bound l p hp
  refine ⟨‖L‖*C,by positivity,fun z hz => ?_⟩
  rw [h.jet_linear L l z hz,mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (he _ hz) (norm_nonneg _))

end Rapid

def rest (F : Phase) (w : Sphere) (x : Ambient) := F.u (x,w) - ⟪x,w.val⟫

structure Result (F : Phase) (g : Field) (w : Sphere) (d : Direction w) : Prop where
  first : Rapid F w (F.variation w d (rest F) 1)
  second : Rapid F w (F.variation w d (rest F) 2)
  v : Rapid F w (F.v w g d)
  secondLapse : Rapid F w (F.secondLapse w g d)
  r : Rapid F w (F.r w g d)
  Nr : Rapid F w (F.nScalar g w (F.r w g d))
  T₁ : Rapid F w (F.T₁ w g d)
  T₂ : Rapid F w (F.T₂ w g d)
  W : Rapid F w (F.firstRemainder w g d)
  Z : Rapid F w (F.secondRemainder w g d)
  D₁ : ∀ v, Rapid F w (fun x => F.tensorD g w (F.T₁ w g d) x v)
  D₂ : ∀ v, Rapid F w (fun x => F.tensorDP g w (F.T₂ w g d) x v)
  PPW : ∀ u v, Rapid F w (fun x => F.vectorPP g w (F.W w g d) x u v)
  PPZ : ∀ u v, Rapid F w (fun x => F.vectorPP g w (F.Z w g d) x u v)
  NW : Rapid F w (F.vectorN g w (F.W w g d))
  NZ : Rapid F w (F.vectorN g w (F.Z w g d))
  Nw : Rapid F w (F.nScalar g w (F.secondLapse w g d))
  bilinearW : ∀ x ∈ F.S w, ∃ A : Ambient →L[ℝ] Ambient →L[ℝ] Ambient,
    ∀ u v, A u v = F.vectorPP g w (F.W w g d) x u v
  bilinearZ : ∀ x ∈ F.S w, ∃ A : Ambient →L[ℝ] Ambient →L[ℝ] Ambient,
    ∀ u v, A u v = F.vectorPP g w (F.Z w g d) x u v
  incoming : ∀ x ∈ F.P w (-2), F.v w g d x = 0 ∧ F.secondLapse w g d x = 0 ∧
    F.r w g d x = 0

end Curvature.Initial.AngularDecay
