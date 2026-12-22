import Curvature.Optical.AngularGeometry.CurvatureFields
import Curvature.Optical.PhaseSlab.Projected
import Curvature.Optical.PhaseSlab.Screen

/-!
# Screen derivatives and the incoming null component

For Definition `st:fd152-3:fields`, on every normal product with a positive optical phase. The
derivative `∇_P F` has its derivative slot restricted to the screen, and `β̲` is the null component
of the curvature that is missing among `α`, `β`, `ρ` and `σ`. All screen slots are extended by the
projection.
-/

open Module Manifold
open scoped Manifold
noncomputable section

namespace Curvature.Dispersive.Rays

open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Optical.AngularGeometry.PositivePhase (pullL)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {p : ℝ × M} {θ : A} {r : ℕ}

/-- The derivative `∇_P F`, which is `∇^P F` with the derivative slot restricted to the screen.
The derivative slot is the first one and every slot is extended by the projection. -/
def nablaP (θ : A) (F : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) (p : ℝ × M) :
    (ℝ × E) [×(r+1)]→L[ℝ] ℝ :=
  (((pullL (P.proj p θ)).comp (D.covT p (bar P θ F))).comp (P.proj p θ)).uncurryLeft

/-- The derivative `∇_L^P F` along the null generator. -/
def nablaL (θ : A) (F : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) (p : ℝ × M) : (ℝ × E) [×r]→L[ℝ] ℝ :=
  P.DP θ F p (P.L p θ)

/-- The curvature `β̲(X) = ½R(X,B,B,L)`, extended by projection. -/
def betaBar (p : ℝ × M) (θ : A) : (ℝ × E) →L[ℝ] ℝ :=
  (1/2 : ℝ) • (((D.metric p).flip (P.B p θ)).comp
    (((D.Rop p).flip (P.B p θ)).flip (P.L p θ))).comp (P.proj p θ)

/-- The derivative `d_P τ` of the trace. -/
def dTau (p : ℝ × M) (θ : A) : (ℝ × E) →L[ℝ] ℝ := P.gradP θ (fun q => tau P q θ) p

/-- The field `μ = Bτ - ντ`. -/
def mu (p : ℝ × M) (θ : A) : ℝ :=
  diff J (fun q => tau P q θ) p (P.B p θ) - (P.jet p θ).nu * tau P p θ

/-- The derivative `Bb` of the null lapse. -/
def Bb (p : ℝ × M) (θ : A) : ℝ := diff J (fun q => P.b q θ) p (P.B p θ)

theorem nablaP_apply (F : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) (X : ℝ × E) (m : Fin r → ℝ × E) :
    nablaP P θ F p (Fin.cons X m) = P.DP θ F p (P.proj p θ X) m := by
  rw [nablaP,ContinuousLinearMap.uncurryLeft_apply,Fin.cons_zero,Fin.tail_cons]
  rfl

theorem betaBar_apply (X : ℝ × E) : betaBar P p θ X =
    (1/2) * D.four p (P.proj p θ X) (P.B p θ) (P.B p θ) (P.L p θ) := rfl

theorem dTau_apply (X : ℝ × E) :
    dTau P p θ X = diff J (fun q => tau P q θ) p (P.proj p θ X) := rfl

end Curvature.Dispersive.Rays
