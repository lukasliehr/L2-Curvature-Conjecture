import Curvature.Initial.AngularChain.Round
import Curvature.Initial.Inversion.Metric.Basic
import Curvature.Initial.Double
import Curvature.Sobolev.Gradient

/-!
# A background and a compact remainder

Definition `st:initial-dd:symbol`. Only the angular background and
the remainder are stored. Spatial derivatives of the remainder
are classical except for the derivative of its angular differential.
For smooth coefficient rows, smoothness of the entire amplitude
also recovers smooth backgrounds, by evaluation outside the ball.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Manifold Real
noncomputable section

namespace Curvature.Initial.StructuredSymbol
open Angular (Sphere Space planeAt)
open CapArea (frame)
open Inversion (Amplitude)
open Sobolev (Gradient)

local notation "J" => ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2)

structure Symbol (R₀ : ℝ) where
  background : Sphere → ℂ
  remainder : Amplitude
  background_regular : ContMDiff (𝓡 2) 𝓘(ℝ,ℂ) 1 background
  joint : ContMDiff J 𝓘(ℝ,ℂ) 1 remainder
  spatial : ∀ w, ContDiff ℝ 2 (fun x => remainder (x,w))
  zero : ∀ x w, R₀ ≤ ‖x‖ → remainder (x,w) = 0

def F (ε D E : ℝ) := E + ε * D

namespace Symbol

variable {R₀ : ℝ} (b : Symbol R₀)

def value : Amplitude := fun z => b.background z.2 + b.remainder z
def r (w : Sphere) (x : Space) := b.remainder (x,w)
def dr (w : Sphere) (e : planeAt w) (x : Space) :=
  AngularChain.d (fun z => b.remainder (x,z)) w e

def backgroundSize (w : Sphere) :=
  √(∑ i, ‖AngularChain.d b.background w (frame w i)‖^2)

theorem value_regular : ContMDiff J 𝓘(ℝ,ℂ) 1 b.value :=
  (b.background_regular.comp contMDiff_snd).add b.joint

theorem value_spatial (w : Sphere) : ContDiff ℝ 2 (fun x => b.value (x,w)) :=
  (contDiff_const (c := b.background w)).add (b.spatial w)

theorem eq_background (x : Space) (w : Sphere) (hx : R₀ ≤ ‖x‖) :
    b.value (x,w) = b.background w := by rw [value,b.zero x w hx,add_zero]

theorem background_smooth (hb : ContMDiff J 𝓘(ℝ,ℂ) ∞ b.value) :
    ContMDiff (𝓡 2) 𝓘(ℝ,ℂ) ∞ b.background := by
  let x := R₀ • Sobolev.axis (0 : Fin 3)
  have hx : R₀ ≤ ‖x‖ := by
    simp [x,norm_smul,Sobolev.axis,Real.norm_eq_abs,le_abs_self]
  rw [show b.background = fun w => b.value (x,w) from funext fun w => (b.eq_background x w hx).symm]
  exact hb.comp (contMDiff_const.prodMk contMDiff_id)

theorem remainder_smooth (hb : ContMDiff J 𝓘(ℝ,ℂ) ∞ b.value) :
    ContMDiff J 𝓘(ℝ,ℂ) ∞ b.remainder := by
  have he : b.remainder = fun z => b.value z - b.background z.2 := by
    funext z
    simp [value]
  rw [he]
  exact hb.sub ((b.background_smooth hb).comp contMDiff_snd)

def one (R₀ : ℝ) : Symbol R₀ where
  background _ := 1
  remainder _ := 0
  background_regular := contMDiff_const
  joint := contMDiff_const
  spatial _ := contDiff_const
  zero _ _ _ := rfl

@[simp] theorem one_value (R₀ : ℝ) (z : Space × Sphere) : (one R₀).value z = 1 := by
  simp [one,value]

theorem one_dr (R₀ : ℝ) (w : Sphere) (e : planeAt w) :
    (one R₀).dr w e = fun _ => 0 := by
  funext x
  simp [one,dr,AngularChain.d,Function.comp_def]

@[simp] theorem one_backgroundSize (R₀ : ℝ) (w : Sphere) :
    (one R₀).backgroundSize w = 0 := by
  simp [backgroundSize,AngularChain.d,one,Function.comp_def]

end Symbol

/-- Turn Cartesian weak partials into a metric gradient, exactly as
for the real and imaginary components of a classical differential. -/
def raise (M : Double.Metric) (x : Space) (q : Gradient 3 ℂ) : Space × Space :=
  ((M.dot x).inverse (∑ i : Fin 3, (q i).re • EuclideanSpace.proj i),
   (M.dot x).inverse (∑ i : Fin 3, (q i).im • EuclideanSpace.proj i))

def gradientSize (M : Double.Metric) (f : Space → ℂ) (x : Space) :=
  M.complexLength x ((M.complexGradient f).1 x,(M.complexGradient f).2 x)

def mixedSize (M : Double.Metric) (q : Fin 2 → Space → Gradient 3 ℂ) (x : Space) :=
  √(∑ i, M.complexLength x (raise M x (q i x)) ^ 2)

theorem gradient_zero (M : Double.Metric) :
    gradientSize M (fun _ => 0) = fun _ => 0 := by
  funext x
  simp [gradientSize,Double.Metric.complexGradient,Double.Metric.complexLength,
    Double.Metric.grad,Chart.scalarGradient]

theorem mixed_zero (M : Double.Metric) : mixedSize M (fun _ _ => 0) = fun _ => 0 := by
  funext x
  simp [mixedSize,raise,Double.Metric.complexLength]

theorem directional_zero {M : Double.Metric} (p : Double.Phase M)
    (hu : M.Ω = univ) : p.complexSize (fun _ => 0) = fun _ => 0 := by
  funext x
  obtain ⟨z,_,he,_⟩ := p.complex_attained (x := x) (by rw [hu]; trivial) (fun _ => 0)
  rw [← he]
  suffices M.complexHessian (fun _ => 0) x z.1 z.2 = 0 by rw [this,norm_zero]
  apply Complex.ext <;> simp [Double.Metric.complexHessian,Double.Metric.hess,Chart.scalarHessian,
    Chart.oneFormD_apply]

theorem weak_zero : Sobolev.HasWeakGradient ⊤ (fun _ : Space => (0:ℂ)) (fun _ => 0) := by
  have hd (j : Fin 3) := Sobolev.hasWeakDeriv_of_contDiffOn (μ := volume) (Ω := ⊤)
    (contDiffOn_const (c := (0:ℂ))) (Sobolev.axis j)
  exact ⟨(hd 0).source,fun j => by simpa [Sobolev.axis] using hd j⟩

end Curvature.Initial.StructuredSymbol
