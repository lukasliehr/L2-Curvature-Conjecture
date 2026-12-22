import Curvature.Initial.RowMultiplier.Restriction
import Curvature.Initial.CapFactor

/-!
# The two powers of the surviving symbol

The constant symbol invokes the one-symbol tests with size one. The
right spectral power is conjugated only after the synthesis integral.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowMultiplier
open Angular (Sphere Space)
open StructuredSymbol (Pair Symbol weighted)
open DiagonalCaps (Side)
open RowDecomposition (bulk)
open RowRadial (ray pulse quotient profile b)
open Inversion (Amplitude)
open RicciCoordinates (Mat)
open Differentiate (unit normalization)
open Bounds (Bounded)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

def power (P : Pair) (a : Symbol P.G.R₀) (j : ℕ) : Amplitude :=
  fun z => (P.G.a z.2 z.1 : ℂ) * a.value z ^ j

variable {P : Pair} {s t : Side P.caps} {D E K Cco cT : ℝ} {a : Symbol P.G.R₀}
    {A : Mat 3} {j : ℕ}

local notation "C" => CapFactor.cost P.C₁ P.caps.c P.caps.C₀ K Cco cT

theorem transverse (h : CapFactor.Data P s t a D E K Cco cT A) :
    Bounded (weighted P.G a 1) ∧ Transverse P s t (weighted P.G a 1) C D := by
  refine ⟨CapAmplitude.weighted_bounded h,fun f g w hw => ?_⟩
  exact h.estimate f hw (RowRadial.profile_continuous t g w) (RowRadial.profile_bounded t g w)
    (RowRadial.profile_mem t g w)

theorem power_bound
    (h₀ : ∃ A, CapFactor.Data P s t (Symbol.one P.G.R₀) 1 0 K Cco cT A)
    (h₁ : ∃ A, CapFactor.Data P s t a P.D P.E K Cco cT A) (hj : j ≤ 1) :
    Bounded (power P a j) ∧ Transverse P s t (power P a j) C (P.D^j) := by
  interval_cases j
  · have he : power P a 0 = weighted P.G (Symbol.one P.G.R₀) 1 := by
      funext z
      simp [power,weighted]
    rw [he,pow_zero]
    exact transverse h₀.choose_spec
  · have he : power P a 1 = weighted P.G a 1 := by
      funext z
      simp only [power,weighted,pow_one,mul_comm]
    rw [he,pow_one]
    exact transverse h₁.choose_spec

theorem left_power (P : Pair) (j : ℕ) (x : Space) (w : Sphere) :
    power P P.b j (x,w) = bulk P .left j w x := rfl

theorem right_power (P : Pair) (j : ℕ) (x : Space) (w : Sphere) :
    star (power P P.c j (x,w)) = bulk P .right j w x := by
  simp [power,bulk,RowFields.symbol]

end Curvature.Initial.RowMultiplier
