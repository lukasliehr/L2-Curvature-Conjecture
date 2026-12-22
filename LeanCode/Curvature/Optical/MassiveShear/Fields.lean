import Curvature.Optical.AngularGeometry.CurvatureFields
import Curvature.Optical.AngularGeometry.ScreenNorm
import Curvature.Optical.PhaseSlab.Norms
import Curvature.Optical.PhaseSlab.Screen

/-!
# Further coefficients of the prepared family

For `st:a19-massive-shear:setting`. The incoming curvature `β̲` is `½R(·,B,B,L)` on the screen.
The derivative `𝐃_P A` of a vector field in the screen directions has the square sum norm over an
orthonormal pair of the screen, with the observer norm of its values.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab
open Bel.Null (Index)
open Chart (Form Lin)
open PhaseSlab (observer vsize)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {p : ℝ × M} {θ : A}

/-- The curvature `β̲(X) = ½R(X,B,B,L)`, extended by projection. -/
def betaBar (p : ℝ × M) (θ : A) : (ℝ × E) →L[ℝ] ℝ :=
  (1/2 : ℝ) • (((D.metric p).flip (P.B p θ)).comp
    (((D.Rop p).flip (P.B p θ)).flip (P.L p θ))).comp (P.proj p θ)

theorem betaBar_apply (X : ℝ × E) : betaBar P p θ X =
    (1/2) * D.four p (P.proj p θ X) (P.B p θ) (P.B p θ) (P.L p θ) := rfl

/-- The size of a linear map on the screen into the tangent space of the slab, with the observer
norm of its values on an orthonormal pair. -/
def screenSize (p : ℝ × M) (θ : A) (F : (ℝ × E) →L[ℝ] (ℝ × E)) : ℝ :=
  √(∑ a, vsize D p (F (P.somePair p θ a))^2)

/-- The derivative `X ↦ 𝐃_{ΠX} A` of the angular variation `A = d_ω N(ϑ)` of the normal. -/
def dA (p : ℝ × M) (θ : A) (ϑ : TangentSpace 𝓘(ℝ,G) θ) : (ℝ × E) →L[ℝ] (ℝ × E) :=
  (D.cov p fun q => P.W q θ ϑ).comp (P.proj p θ)

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A]

variable {P} in
/-- The size of a linear map on the screen is the same in every orthonormal pair. -/
theorem screenSize_eq (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) {e : Index → ℝ × E}
    (h : P.ScreenPair p θ e) (F : (ℝ × E) →L[ℝ] (ℝ × E)) :
    screenSize P p θ F = √(∑ a, vsize D p (F (e a))^2) := by
  have hs : P.ScreenPair p θ (P.somePair p θ) := by
    have hh : ∃ e, P.ScreenPair p θ e := ⟨e,h⟩
    rw [PositivePhase.somePair,dif_pos hh]
    exact hh.choose_spec
  have key (f : Index → ℝ × E) : ∑ a, vsize D p (F (f a))^2 =
      ∑ a, (((observer D p).bilinearComp F F) (f a)) (f a) :=
    Finset.sum_congr rfl fun a _ => PhaseSlab.vsize_sq D hp _
  let S : Form (ℝ × E) := ((observer D p).bilinearComp F F).bilinearComp (P.proj p θ) (P.proj p θ)
  have hS (f : Index → ℝ × E) (hf : P.ScreenPair p θ f) :
      ∑ a, (((observer D p).bilinearComp F F) (f a)) (f a) = trace (D.metric p) S := by
    refine Eq.trans ?_ (trace_eq (P.laws hp hθ).invertible (P.laws hp hθ).symm
      (fun X => hf.proj hp hθ X) ?_).symm
    · exact Finset.sum_congr rfl fun a _ => by
        simp only [S,ContinuousLinearMap.bilinearComp_apply,hf.fix hp hθ]
    · intro X Y
      simp only [S,ContinuousLinearMap.bilinearComp_apply]
      rw [show P.proj p θ (P.proj p θ X) = P.proj p θ X from (P.laws hp hθ).proj_proj X]
  rw [screenSize,key,key,hS _ hs,hS _ h]

end Curvature.Optical.MassiveShear
