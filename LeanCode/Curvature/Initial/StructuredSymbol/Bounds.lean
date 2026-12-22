import Curvature.Initial.StructuredSymbol.Basic
import Curvature.Initial.DiagonalCaps.Bounds

/-!
# Spatial and angular tests for the remainder

Definition `st:initial-dd:symbol`, (S1) and (S3). The angular
differential uses the two slots of the round orthonormal frame.
Its H¹ representatives use Cartesian volume, and the same
differential is differentiated weakly in the mixed term, where
the spatial index is raised with the metric. All essential
suprema and leaf suprema retain their extended values.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.StructuredSymbol
open Angular (Sphere Space)
open CapArea (frame)
open DiagonalCaps (Geometry)
open Sobolev (Gradient Hs HasWeakGradient)

def S1 (G : Geometry) (b : Symbol G.R₀) (D : ℝ) : Prop :=
  ∀ w : Sphere, ∃ f : Fin 2 → Hs 1 3 ℂ,
    (∀ i, ⇑(Hs.physical zero_le_one (f i)) =ᵐ[volume] b.dr w (frame w i)) ∧
    ‖b.background w‖ₑ + ENNReal.ofReal (b.backgroundSize w) + eLpNorm (b.r w) ⊤ G.volumeG +
      ENNReal.ofReal (√(∑ i, ‖f i‖^2)) ≤ ENNReal.ofReal D

def traceGradient (G : Geometry) (b : Symbol G.R₀) (w : Sphere) :=
  G.traceSup w (gradientSize G.metric (b.r w))

def S3 (G : Geometry) (b : Symbol G.R₀) (E : ℝ) : Prop :=
  ∀ w : Sphere, ∃ q : Fin 2 → Space → Gradient 3 ℂ,
    (∀ i, HasWeakGradient ⊤ (b.dr w (frame w i)) (q i)) ∧
    eLpNorm (gradientSize G.metric (b.r w)) 2 G.volumeG +
    eLpNorm (gradientSize G.metric (b.r w)) 4 G.volumeG +
    traceGradient G b w + eLpNorm ((G.phase w).complexSize (b.r w)) 2 G.volumeG +
    eLpNorm (mixedSize G.metric q) 2 G.volumeG ≤ ENNReal.ofReal E

variable {G : Geometry} {b : Symbol G.R₀} {D E : ℝ}

theorem S1.lower (h : S1 G b D) (w : Sphere) :
    ‖b.background w‖ₑ + eLpNorm (b.r w) ⊤ G.volumeG ≤ ENNReal.ofReal D := by
  obtain ⟨_,_,he⟩ := h w
  exact (add_le_add_left (le_self_add : ‖b.background w‖ₑ ≤
    ‖b.background w‖ₑ + ENNReal.ofReal (b.backgroundSize w)) _).trans (le_self_add.trans he)

/-- An arbitrary weak representative in (S3) coincides a.e. with
the L² gradient attached to each Fourier class in (S1). -/
theorem mixed_agrees {w : Sphere} {i : Fin 2} {f : Hs 1 3 ℂ} {q : Space → Gradient 3 ℂ}
    (hf : ⇑(Hs.physical zero_le_one f) =ᵐ[volume] b.dr w (frame w i))
    (hq : HasWeakGradient ⊤ (b.dr w (frame w i)) q) :
    ∃ g : Sobolev.L2Class 3 (Gradient 3 ℂ), ⇑g =ᵐ[volume] q ∧
      ‖f‖ ^ 2 = ‖Hs.physical zero_le_one f‖ ^ 2 + ‖g‖ ^ 2 := by
  obtain ⟨g,hg⟩ := Hs.exists_gradient f
  refine ⟨g,?_,Hs.norm_one_sq hg⟩
  have hw : HasWeakGradient ⊤ (b.dr w (frame w i)) g :=
    ⟨hq.1,fun j => (hg.2 j).congr (ae_restrict_of_ae hf) .rfl⟩
  simpa using hw.unique hq

theorem one_S1 (G : Geometry) : S1 G (Symbol.one G.R₀) 1 := by
  intro w
  refine ⟨fun _ => 0,fun i => ?_,?_⟩
  · rw [Symbol.one_dr,map_zero]
    exact Lp.coeFn_zero _ _ _
  · rw [Symbol.one_backgroundSize,show (Symbol.one G.R₀).r w = 0 from rfl,eLpNorm_zero]
    simp [Symbol.one]

theorem one_S3 (G : Geometry) : S3 G (Symbol.one G.R₀) 0 := by
  intro w
  refine ⟨fun _ _ => 0,fun i => ?_,?_⟩
  · rw [Symbol.one_dr]
    exact weak_zero
  · have he : (Symbol.one G.R₀).r w = fun _ => 0 := rfl
    simp only [traceGradient,Geometry.traceSup,he,gradient_zero,mixed_zero,directional_zero (G.phase w) rfl]
    simp

end Curvature.Initial.StructuredSymbol
