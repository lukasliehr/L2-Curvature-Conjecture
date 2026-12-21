import Curvature.Registration.Family.Scalar.Field
import Curvature.Registration.Family.Phases.Generator

/-!
# Full normalized optical faces on the scalar cut

Both signs, every angle and every level are retained. The domain
is the entire scalar cylinder, before the graph and radial cuts.
The scalar phase is the original phase in normal labels.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family.Base

open Harmonic (X)
open Temporal (Model)
open Extension.Classical (Choices Setup)
open Angular (Sphere)
open ScalarRegion (CutData Germ Field Optical)
local notation "L" => 𝓡∂ 4

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A)

theorem scalar_differential (f : I.cap.R.M → ℝ) (hf : SmoothScalar L f)
    {p : Model} (hp : p ∈ I.cut.O) (v : Model) :
    fderivWithin ℝ (f ∘ I.cap.R.Y) I.cut.O p v =
      mvfderiv L f (I.cap.R.Y p) (I.cap.R.frame p.1 p.2 v) := by
  have hd : MDifferentiableWithinAt 𝓘(ℝ,Model) L I.cap.R.Y I.cut.O p :=
    ((I.cap.R.Y_smooth.mono I.cut_sub) p hp).mdifferentiableWithinAt (by simp)
  have he := mfderiv_comp_mfderivWithin p (hf.mdifferentiable (I.cap.R.Y p))
    hd (I.cut.unique p hp).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at he
  rw [I.cap.R.frame_eq_on I.cut.unique I.cut_sub hp]
  exact DFunLike.congr_fun he v

def phase (P : UnitPhase I.cap.R) (θ : Sphere) :
    Bel.Phase (I.cut.optics I.cut.tube I.cut.open_tube Subset.rfl) where
  u := P.u θ ∘ I.cap.R.Y
  b := P.b θ ∘ I.cap.R.Y
  «L» := P.coordL θ
  smoothu p hp := Germ.restrict
    (I.cap.R.scalar_germ (I.cut_sub hp) ((P.setting θ).smooth_u (I.cap.R.Y p))) I.cut_sub
  smoothb p hp := Germ.restrict
    (I.cap.R.scalar_germ (I.cut_sub hp) ((P.setting θ).smooth_b (I.cap.R.Y p))) I.cut_sub
  smoothL p hp := Germ.restrict (P.coordL_smooth θ p (I.cut_sub hp)) I.cut_sub
  positive p _ := P.positive θ (I.cap.R.Y p)
  null _ hp := P.coordL_null θ (I.cut_sub hp)
  differential p hp v := by
    refine (I.scalar_differential (P.u θ) (P.setting θ).smooth_u hp v).trans ?_
    change _ = _ * I.cap.R.coordMetric p (P.coordL θ p) v
    rw [P.differential,I.cap.R.coordMetric_apply,P.push_coordL θ (I.cut_sub hp)]
    rfl
  normalized p hp := by
    change -I.cap.R.coordMetric p (I.cap.R.coordT p) (P.coordL θ p) = 1
    rw [I.cap.R.coordMetric_symm,P.coordL_normalized θ (I.cut_sub hp),neg_neg]

def optical (P : UnitPhase I.cap.R) (θ : Sphere) (v : ℝ) : Optical I.cut I.cut.last where
  W := I.cut.tube
  openW := I.cut.open_tube
  sub := Subset.rfl
  contains _ h := h.1.1.1
  phase := I.phase P θ
  v := v

def optics (idx : Fin 2 × Sphere × ℝ) : Optical I.cut I.cut.last :=
  I.optical (I.cap.B.phases idx.1) idx.2.1 idx.2.2

theorem optical_level (P : UnitPhase I.cap.R) (θ : Sphere) (v : ℝ) :
    (I.optical P θ v).level = {p ∈ I.cut.O | P.u θ (I.cap.R.Y p) = v} := rfl

theorem optical_push (P : UnitPhase I.cap.R) (θ : Sphere) (v : ℝ) {p : Model}
    (hp : p ∈ I.cut.O) :
    I.cap.R.frame p.1 p.2 ((I.optical P θ v).phase.L p) = P.L θ (I.cap.R.Y p) :=
  P.push_coordL θ (I.cut_sub hp)

end Curvature.Registration.Family.Base
