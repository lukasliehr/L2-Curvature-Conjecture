import Curvature.Parabolic.Fourier.Multiplier
import Curvature.Parabolic.Composition.Jet.Scalar
import Curvature.Initial.ForcedStrip.Norms.Fourier
import Curvature.Sobolev.Seminorm

/-!
# Coordinate differentiation on every horizontal Fourier order

For `st:fd062-2:fourier-derivative` the Sobolev distribution
action is bilinear. Reflection in its frequency formula produces
the integration-by-parts sign, also at negative order.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal InnerProductSpace Topology Real ContDiff SchwartzMap Distributions
noncomputable section

namespace Curvature.Initial.Horizontal.FourierDerivative

open Parabolic
open Parabolic.Graph (Plane)
open Sobolev (L2Class Hs axis symbol schwartzD)
open Sobolev.VectorDistribution (complexInjection schwartz Test)
open ForcedStrip.Norms (Horizontal)
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

theorem multiplier (b : ℝ) (i : Fin 2) : Multiplier b (b-1) (symbol [axis i]) where
  measurable := (Sobolev.continuous_symbol _).measurable
  bound ξ := by
    have hh := Sobolev.norm_multiSymbol_le (m := 1) (α := Mixed.unitIndex i)
      (by simp [Mixed.unitIndex]) ξ
    rw [← Sobolev.symbol_coordinates,axis_directions,pow_one] at hh
    rwa [show b-(b-1) = 1 by ring,Real.rpow_one]

def derivative (b : ℝ) (i : Fin 2) : Horizontal b →L[ℂ] Horizontal (b-1) :=
  (multiplier b i).op ℂ

theorem norm_le (b : ℝ) (i : Fin 2) : ‖derivative b i‖ ≤ 1 :=
  (multiplier b i).op_norm ℂ

theorem frequency (b : ℝ) (i : Fin 2) (u : Horizontal b) :
    (derivative b i u).frequency =ᵐ[volume] fun ξ => symbol [axis i] ξ • u.frequency ξ :=
  (multiplier b i).frequency u

theorem test (b : ℝ) (i : Fin 2) (φ : 𝓢(Plane,ℂ)) :
    derivative b i (Hs.ofSchwartz b φ) = Hs.ofSchwartz (b-1) (schwartzD [axis i] φ) := by
  apply Hs.frequency_ext
  filter_upwards [frequency b i (Hs.ofSchwartz b φ),Hs.frequency_ofSchwartz b φ,
    Hs.frequency_ofSchwartz (b-1) (schwartzD [axis i] φ)] with ξ hh ha hb
  rw [hh,ha,hb,Sobolev.fourier_schwartzD,smul_eq_mul]

theorem action (b : ℝ) (i : Fin 2) (u : Horizontal b) (φ : 𝓢(Plane,ℂ)) :
    Hs.action (b-1) (derivative b i u) φ = -Hs.action b u (schwartzD [axis i] φ) := by
  rw [Hs.action_integral,Hs.action_integral,← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [frequency b i u] with ξ h
  rw [h,Sobolev.fourier_schwartzD]
  simp only [symbol,List.map_singleton,List.prod_singleton,inner_neg_left,
    Complex.ofReal_neg,smul_eq_mul]
  ring

theorem distribution (b : ℝ) (i : Fin 2) (u : Horizontal b) (φ : Test 2 ℂ) :
    (complexInjection (b-1) (derivative b i u)).val φ =
      -(complexInjection b u).val (Sobolev.testD [axis i] φ) := by
  have he : schwartzD [axis i] (schwartz φ) = schwartz (Sobolev.testD [axis i] φ) := by
    ext x
    rw [Sobolev.schwartzD_coe]
    exact congrFun (Sobolev.directional_testD φ [axis i]) x
  rw [Sobolev.VectorDistribution.complexInjection_apply,
    Sobolev.VectorDistribution.complexInjection_apply,action,he]

theorem unique (b : ℝ) (i : Fin 2) (T : Horizontal b →L[ℂ] Horizontal (b-1))
    (h : ∀ φ : 𝓢(Plane,ℂ), HasCompactSupport (φ : Plane → ℂ) →
      T (Hs.ofSchwartz b φ) = Hs.ofSchwartz (b-1) (schwartzD [axis i] φ)) :
    T = derivative b i := by
  apply ContinuousLinearMap.ext
  intro u
  refine closure_minimal (t := {x | T x = derivative b i x}) ?_
    (isClosed_eq T.continuous (derivative b i).continuous) (ForcedStrip.Norms.tests_dense b u)
  rintro _ ⟨φ,hφ,rfl⟩
  exact (h φ hφ).trans (test b i φ).symm

end Curvature.Initial.Horizontal.FourierDerivative
