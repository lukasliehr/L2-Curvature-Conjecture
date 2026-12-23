import Curvature.Optical.MassiveShear.CapBounds
import Curvature.Optical.MassiveShear.Differentiation.Equation
import Curvature.Optical.MassiveShear.Endpoint
import Curvature.Optical.MassiveShear.Residual.Quadratic
import Curvature.Optical.MassiveShear.Transverse.Commuted
import Curvature.Optical.MassiveShear.Transverse.Expansion
import Curvature.Optical.ParallelFrame.RaySup.Basic

/-!
# Smooth fields along a cut

For `st:fd116-2:transverse`. The incoming curvature one-form is a smooth screen field of the slab.
Along the transported chart of a cut the size of a screen tensor is continuous, and a smooth
function of the slab is smooth with the differential `v ↦ df(lift v)`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Angular (Sphere Space)
open Heat.Parameter (Time)
open PhaseSlab (tau)
open Sharp (X)
open Sharp.Frame (Word)
open ClosedData (coords)

section Curvature

variable {J : Curvature.Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O)

/-- The incoming curvature one-form is a smooth screen field. -/
theorem betaBar_screen : P.ScreenField fun p θ => one (betaBar P p θ) where
  smooth := .of fun ψ hψ => ⟨fun χ hχ q => one ((1/2 : ℝ) • ((((P.optics hχ hψ).g q.1).flip
      ((P.optics hχ hψ).B q)).comp ((((P.optics hχ hψ).Rop q.1).flip
        ((P.optics hχ hψ).B q)).flip ((P.optics hχ hψ).L q))).comp ((P.optics hχ hψ).proj q)),
    fun θ hθ => ⟨fun χ hχ => by
      have hR : (P.optics hχ hψ).Smooth (fun q => (P.optics hχ hψ).Rop q.1) :=
        .lift (P.optics hχ hψ).toLocalMetric.smooth_Rop
      have hg : (P.optics hχ hψ).Smooth
          (fun q => ((P.optics hχ hψ).g q.1).flip ((P.optics hχ hψ).B q)) :=
        (P.optics hχ hψ).toLocalMetric.smooth_metric.flip.apply LocalOptics.smooth_B
      have h := (hR.flip.apply LocalOptics.smooth_B).flip.apply LocalOptics.smooth_L
      exact one.contDiff.comp_contDiffOn
        (((Patch.Smooth.const (1/2:ℝ)).smul (hg.comp h)).comp LocalOptics.smooth_proj),
    fun χ hχ p hp hx => ContinuousMultilinearMap.ext fun m => by
      have hR := P.jet_chart hχ hψ hp hx hθ
      have h₁ := P.L_chart hχ hψ hp hx hθ
      have h₂ : (P.optics hχ hψ).proj (coords χ p,ψ θ) (frame χ p (m 0)) =
        frame χ p (P.proj p θ (m 0)) := (hR.proj (m 0)).symm
      have h₃ : (P.optics hχ hψ).B (coords χ p,ψ θ) = frame χ p (P.B p θ) := hR.B.symm
      have h₄ := four_optics (P := P) hψ hχ hp hx (P.proj p θ (m 0)) (P.B p θ) (P.B p θ) (P.L p θ)
      change (1/2) * D.four p (P.proj p θ (m 0)) (P.B p θ) (P.B p θ) (P.L p θ) =
        (1/2) * (P.optics hχ hψ).four (coords χ p)
          ((P.optics hχ hψ).proj (coords χ p,ψ θ) (frame χ p (m 0)))
          ((P.optics hχ hψ).B (coords χ p,ψ θ)) ((P.optics hχ hψ).B (coords χ p,ψ θ))
          ((P.optics hχ hψ).L (coords χ p,ψ θ))
      rw [h₁,h₂,h₃,h₄]⟩⟩
  screen p hp θ hθ := ContinuousMultilinearMap.ext fun m => by
    have h : P.proj p θ (P.proj p θ (m 0)) = P.proj p θ (m 0) := (P.laws hp hθ).proj_proj _
    change betaBar P p θ (P.proj p θ (m 0)) = betaBar P p θ (m 0)
    rw [betaBar_apply,betaBar_apply,h]

end Curvature

namespace Sheet

variable {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere} (C : Sheet G t θ)

/-- The size of a screen tensor is continuous on the cut. -/
theorem mag_continuous {r : ℕ} {T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ}
    (hT : G.phase.ScreenTensor θ T) : Continuous fun y => G.mag θ T (C.Φ y) := by
  have h : (fun y => G.mag θ T (C.Φ y)) = fun y => √(∑ w : Word r, C.entry T w y ^ 2) := by
    funext y
    exact ((Real.sqrt_sq (G.phase.size_nonneg _)).symm.trans
      (congrArg Real.sqrt (C.size_frame y (T (C.Φ y)))))
  rw [h]
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun w _ =>
    (C.entry_smooth hT w).continuous.pow 2)

variable {f : ℝ × Space → ℝ}
    (hf : SmoothFunction (Curvature.Time.Domain.closedInterval G.pos) Space f)
include hf

theorem scalar_smooth : ContDiff ℝ ∞ fun y => f (C.Φ y) := by
  have h₁ : ContDiffOn ℝ ∞ f (region (Curvature.Time.Domain.closedInterval G.pos)
      (chartAt Space (0 : Space))) := hf _ (IsManifold.chart_mem_maximalAtlas 0)
  exact contDiffOn_univ.mp (h₁.comp C.Φ_smooth.contDiffOn fun y _ =>
    ⟨⟨C.time,mem_univ _⟩,mem_univ _,mem_univ _⟩)

theorem scalar_deriv (y v : X) : fderiv ℝ (fun y => f (C.Φ y)) y v =
    NormalSlab.diff (Curvature.Time.Domain.closedInterval G.pos) f (C.Φ y) (C.lift y v) := by
  have h₁ : ContDiffOn ℝ ∞ f (region (Curvature.Time.Domain.closedInterval G.pos)
      (chartAt Space (0 : Space))) := hf _ (IsManifold.chart_mem_maximalAtlas 0)
  have h₂ : HasFDerivAt (fun y => f (C.Φ y)) ((fderivWithin ℝ f (Slab.side (Icc 0 S) Space)
      (C.Φ y)).comp (fderiv ℝ C.Φ y)) y :=
    ((((h₁ (C.Φ y) ⟨⟨C.time,mem_univ _⟩,mem_univ _,mem_univ _⟩).mono
      fun p hp => ⟨hp,mem_univ _,mem_univ _⟩)
      |>.differentiableWithinAt (by simp)).hasFDerivWithinAt.comp_hasFDerivAt y
        ((C.Φ_smooth.differentiable (by simp)) y).hasFDerivAt
          (.of_forall fun _ => ⟨C.time,mem_univ _⟩))
  rw [h₂.fderiv,ContinuousLinearMap.comp_apply,C.tangent]
  rfl

end Sheet

end Curvature.Optical.MassiveShear
