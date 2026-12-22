import Curvature.Exterior.GreenLapse.Abstract.Squares
import Curvature.Exterior.GreenLapse.Multiply

/-!
# Testing one inverse with a localized second inverse

For `st:fd094-1:green-lapse`, use the actual representatives of the
two energy solutions in the common orthonormal frame. This retains
integrability of each of the four pairings before subtraction.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.GreenLapse

open Harmonic (X volumeMeasure)
open Hilbert.ManifoldEnergy (tests frame d SobolevBound Space smooth compact)
open Green (Source UnitSource inverse)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {S r K : ℝ} {D : Set M} {χ θ : tests M}
local notation "μ" => volumeMeasure hg

def tested {h : SobolevBound hg S} (U V : Space h) (b : tests M) (x : M) : ℝ :=
  ⟪U.differential x,b.val x • V.differential x + V.value x • d hg (frame hg) b.val x⟫

theorem testing (h : SobolevBound hg S) (q : Source hg) (V : Space h) (b : tests M) :
    Integrable (tested (inverse h q) V b) μ ∧
    (∫ x, tested (inverse h q) V b x ∂μ) = ∫ x, (b.val x * q x) * V.value x ∂μ := by
  obtain ⟨W,hw,hd⟩ := multiply b V
  obtain ⟨hi,he,_⟩ := Hilbert.EnergySpace.inner_representatives (inverse h q) W
    EventuallyEq.rfl hd.symm
  refine ⟨hi,he.symm.trans ((Green.inverse_pair h q W).trans (integral_congr_ae ?_))⟩
  filter_upwards [hw] with x hx
  rw [hx,mul_left_comm,mul_assoc]

def testSquare (θ : tests M) : tests M :=
  ⟨θ.val * θ.val,(smooth θ).mul (smooth θ),(compact θ).mul_right⟩

theorem square_test_zero (h : SobolevBound hg S) {q : Source hg}
    (hθ : ∀ᵐ x ∂μ, θ.val x * q x = 0) :
    (∫ x, tested (inverse h q) (inverse h q) (testSquare θ) x ∂μ) = 0 := by
  rw [(testing h q _ _).2]
  apply integral_eq_zero_of_ae
  filter_upwards [hθ] with x hx
  change θ.val x * θ.val x * q x * _ = 0
  rw [mul_assoc (θ.val x),hx,mul_zero,zero_mul]

theorem Cutoffs.combination (hc : Cutoffs hg D r K χ θ)
    {h : SobolevBound hg S} (U V : Space h) (x : M) :
    tested U V χ x - tested V U χ x - tested U U (testSquare θ) x -
      tested V V (testSquare θ) x ≤
    2 * (K/r)^2 * D.indicator (fun y => U.value y ^ 2 + V.value y ^ 2) x := by
  have hp := hc.pointwise x (U.value x) (V.value x) (U.differential x) (V.differential x)
  dsimp only [tested,testSquare,Pi.mul_apply]
  rw [d_mul hg θ θ x]
  refine hp.trans_eq ?_
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx,indicator_of_mem hx]
  rw [indicator_of_notMem hx,indicator_of_notMem hx]

end Curvature.Exterior.GreenLapse
