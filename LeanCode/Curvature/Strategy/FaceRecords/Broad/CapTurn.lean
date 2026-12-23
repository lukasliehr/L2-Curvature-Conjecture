import Curvature.Optical.PhaseSlab.ScreenFields
import Curvature.Strategy.FaceRecords.Broad.Faces
import Curvature.Strategy.FaceRecords.Broad.HalfNorm

/-!
# The angular derivatives of the shear and the torsion on the cap

For the directional bounds of `st:fd152-2:angular`. At a fixed point of the initial slice the
projected derivatives `Π(d_ωχ[w])Π` and `Π(d_ωζ[w])` of the slab are the ones of the cap arrays. In
the graph labels their norms are terms of the angular cap row, where the half norm of the first one
dominates its area norm. The norms are intrinsic on the section.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold Topology Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Chart (Form)
open Dispersive (angularD)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.AngularGeometry (direction one two)
open Optical.Cylinder (domain)
open Optical.InitialCap (areaNorm pull)
open Optical.NormalData (Event Sign)
open Optical.Bootstrap.CapFields (half)

local notation "ι" => ContinuousLinearMap.inr ℝ ℝ Space
local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-! ### The derivatives of the cap arrays -/

/-- The restriction of a bilinear form of the slab to spatial vectors. -/
def formPull : Form (ℝ × Space) →L[ℝ] Form Space :=
  (ContinuousLinearMap.compL ℝ Space ((ℝ × Space) →L[ℝ] ℝ) (Space →L[ℝ] ℝ)
      ((ContinuousLinearMap.compL ℝ Space (ℝ × Space) ℝ).flip ι)).comp
    ((ContinuousLinearMap.compL ℝ Space (ℝ × Space) ((ℝ × Space) →L[ℝ] ℝ)).flip ι)

theorem formPull_apply (B : Form (ℝ × Space)) : formPull B = pull B ι := rfl

/-- The restriction of a covector of the slab to spatial vectors. -/
def covectorPull : ((ℝ × Space) →L[ℝ] ℝ) →L[ℝ] Space →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ Space (ℝ × Space) ℝ).flip ι

section Arrays
variable {S : ℝ} (T : TransportedDatum S) (σ : Sign) (θ : Sphere) (w : planeAt θ) (x : Space)

theorem delta_chi (X Y : Space) : InitialCap.delta (capArrays T σ).chi θ x w X Y =
    angularD (fun ν => ((T.phase σ).jet (0,x) ν).chi) θ w (0,X) (0,Y) := by
  have hs := PhaseSlab.chi_smooth (P := T.phase σ) (p := (0,x)) (θ := θ) (zero_time T)
  have h₁ : ContMDiffAt (𝓡 2) 𝓘(ℝ,Form Space) ∞ (fun ν => (capArrays T σ).chi ν x) θ :=
    formPull.contMDiff.contMDiffAt.comp θ hs
  have h₂ := (PhaseSlab.angularD_radial h₁ w).symm
  have h₃ := PhaseSlab.angularD_clm formPull hs w
  exact congrArg (fun B : Form Space => B X Y) (h₂.trans h₃)

theorem delta_zeta (X : Space) : InitialCap.delta (capArrays T σ).zeta θ x w X =
    angularD (fun ν => ((T.phase σ).jet (0,x) ν).zeta) θ w (0,X) := by
  have hs : ContMDiffAt (𝓡 2) 𝓘(ℝ,(ℝ × Space) →L[ℝ] ℝ) ∞
      (fun ν => ((T.phase σ).jet (0,x) ν).zeta) θ :=
    PhaseSlab.jet_smooth (P := T.phase σ) (p := (0,x)) (zero_time T)
      (φ := AngularGeometry.Jet.zeta) AngularGeometry.LocalOptics.smooth_zeta
  have h₁ : ContMDiffAt (𝓡 2) 𝓘(ℝ,Space →L[ℝ] ℝ) ∞ (fun ν => (capArrays T σ).zeta ν x) θ :=
    covectorPull.contMDiff.contMDiffAt.comp θ hs
  have h₂ := (PhaseSlab.angularD_radial h₁ w).symm
  have h₃ := PhaseSlab.angularD_clm covectorPull hs w
  exact congrArg (fun B : Space →L[ℝ] ℝ => B X) (h₂.trans h₃)

/-- `𝔡ζ` is the restriction of the derivative of the extended covector to the screen. -/
theorem zeta_turn_apply (X : ℝ × Space) : (T.phase σ).dzeta (0,x) θ (direction θ w) X =
    angularD (fun ν => ((T.phase σ).jet (0,x) ν).zeta) θ w ((T.phase σ).proj (0,x) θ X) := by
  have hp : ((0:ℝ),x).1 ∈ Icc 0 S := zero_time T
  have hs : ContMDiffAt (𝓡 2) 𝓘(ℝ,(ℝ × Space) →L[ℝ] ℝ) ∞
      (fun ν => ((T.phase σ).jet (0,x) ν).zeta) θ :=
    PhaseSlab.jet_smooth (P := T.phase σ) (p := (0,x)) hp
      (φ := AngularGeometry.Jet.zeta) AngularGeometry.LocalOptics.smooth_zeta
  have h (ν : Sphere) : AngularGeometry.pull ((T.phase σ).proj (0,x) ν)
      (one ((T.phase σ).jet (0,x) ν).zeta) = one ((T.phase σ).jet (0,x) ν).zeta := by
    have hl := (T.phase σ).laws hp (mem_univ ν)
    refine ContinuousMultilinearMap.ext fun m => ?_
    change ((T.phase σ).jet (0,x) ν).zeta (((T.phase σ).jet (0,x) ν).proj (m 0)) = _
    rw [hl.zeta_proj]
    rfl
  have h₂ : angularD (fun ν => one ((T.phase σ).jet (0,x) ν).zeta) θ w =
      one (angularD (fun ν => ((T.phase σ).jet (0,x) ν).zeta) θ w) :=
    PhaseSlab.angularD_clm (F := (ℝ × Space) →L[ℝ] ℝ) (G := (ℝ × Space) [×1]→L[ℝ] ℝ)
      (one (V := ℝ × Space)) hs w
  have h₁ : (T.phase σ).dzeta (0,x) θ (direction θ w) = AngularGeometry.unone
      (AngularGeometry.pull ((T.phase σ).proj (0,x) θ)
        (one (angularD (fun ν => ((T.phase σ).jet (0,x) ν).zeta) θ w))) := by
    rw [← h₂,← AngularGeometry.angular_direction]
    simp only [AngularGeometry.PositivePhase.dzeta,AngularGeometry.PositivePhase.dang₁,
      AngularGeometry.PositivePhase.dang,h]
  rw [h₁]
  rfl

/-- The field `Π(d_ωχ[w])Π` on the slab. -/
def chiTurnField : SlotField 2 := fun q => two ((T.phase σ).dchi q θ (direction θ w))

/-- The field `Π(d_ωζ[w])` on the slab. -/
def zetaTurnField : SlotField 1 := fun q => one ((T.phase σ).dzeta q θ (direction θ w))

theorem chiTurn_array (X Y : Space) :
    pull (InitialCap.delta (capArrays T σ).chi θ x w) ((capArrays T σ).proj θ x) X Y =
      chiTurnField T σ θ w (0,x) fun i => (0,![X,Y] i) := by
  have hp : ((0:ℝ),x).1 ∈ Icc 0 S := zero_time T
  have h₁ := T.phase_proj (σ := σ) (θ := θ) (p := (0,x)) hp (0,X)
  have h₂ := T.phase_proj (σ := σ) (θ := θ) (p := (0,x)) hp (0,Y)
  have h₃ := PhaseSlab.dchi_apply (P := T.phase σ) (p := (0,x)) (θ := θ) hp w (0,X) (0,Y)
  rw [h₁,h₂] at h₃
  exact (delta_chi T σ θ w x _ _).trans h₃.symm

theorem zetaTurn_array (X : Space) :
    (InitialCap.delta (capArrays T σ).zeta θ x w).comp ((capArrays T σ).proj θ x) X =
      zetaTurnField T σ θ w (0,x) fun _ => (0,X) := by
  have hp : ((0:ℝ),x).1 ∈ Icc 0 S := zero_time T
  have h₁ := T.phase_proj (σ := σ) (θ := θ) (p := (0,x)) hp (0,X)
  have h₂ : (T.phase σ).dzeta (0,x) θ (direction θ w) (0,X) =
      angularD (fun ν => ((T.phase σ).jet (0,x) ν).zeta) θ w ((T.phase σ).proj (0,x) θ (0,X)) :=
    zeta_turn_apply T σ θ w x (0,X)
  rw [h₁] at h₂
  exact (delta_zeta T σ θ w x _).trans h₂.symm

end Arrays

set_option maxSynthPendingDepth 3 in
/-- The first angular derivative of the normal on the cap. -/
theorem CapBounds.normal_turn {S Λ : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ}
    {L : LabelCharts h} {p : Heat.Profiles} {a C : ℝ} (B : CapBounds L p a C) (σ : Sign)
    (θ : Sphere) (x : Space) : ‖angularD (fun ν => T.V σ (0,x) ν) θ‖ ≤ C :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (B.second σ θ x)

end Curvature.Strategy.Provisional
