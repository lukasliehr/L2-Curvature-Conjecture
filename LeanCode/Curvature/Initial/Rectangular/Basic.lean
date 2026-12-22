import Curvature.FIO.Coupled.Fourier
import Curvature.Sobolev.SchwartzCoordinates

/-!
# Rectangular partial derivatives on an interval times a disk

Lemma 62.12 (`st:initial-dd:near-supply:series`). Differentiate
in the order z₂, z₁, r, omitting unused letters. The seven derivative
fields are chosen for each spatial point separately. They do not
need any measurability in the spatial variable.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology
noncomputable section

namespace Curvature.Initial.Rectangular

open FIO (X)
set_option maxHeartbeats 480000

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Point := ℝ × Plane

def box (l L R : ℝ) : Set Point := Icc l (l+L) ×ˢ closedBall 0 R
def region (l L R : ℝ) : Set Point := Ioo l (l+L) ×ˢ ball 0 R

def axis : Fin 3 → Point :=
  ![(1,0),(0,Sobolev.axis 0),(0,Sobolev.axis 1)]

def Partial (l L R : ℝ) (i : Fin 3) (f g : Point → ℂ) : Prop :=
  ∀ u ∈ region l L R, HasDerivAt (fun t : ℝ => f (u + t • axis i)) (g u) 0

structure Controlled (l L R A : ℝ) (f : Point → ℂ) : Prop where
  continuous : ContinuousOn f (box l L R)
  bound : ∀ u ∈ box l L R, ‖f u‖ ≤ A

structure Bounds (l L R A : ℝ) (f : Point → ℂ) where
  r : Point → ℂ
  z₁ : Point → ℂ
  z₂ : Point → ℂ
  rz₁ : Point → ℂ
  rz₂ : Point → ℂ
  z₁z₂ : Point → ℂ
  rz₁z₂ : Point → ℂ
  dr : Partial l L R 0 f r
  dz₁ : Partial l L R 1 f z₁
  dz₂ : Partial l L R 2 f z₂
  drz₁ : Partial l L R 0 z₁ rz₁
  drz₂ : Partial l L R 0 z₂ rz₂
  dz₁z₂ : Partial l L R 1 z₂ z₁z₂
  drz₁z₂ : Partial l L R 0 z₁z₂ rz₁z₂
  value : Controlled l L R A f
  br : Controlled l L R A r
  bz₁ : Controlled l L R A z₁
  bz₂ : Controlled l L R A z₂
  brz₁ : Controlled l L R A rz₁
  brz₂ : Controlled l L R A rz₂
  bz₁z₂ : Controlled l L R A z₁z₂
  brz₁z₂ : Controlled l L R A rz₁z₂

end Curvature.Initial.Rectangular
