import Curvature.Exterior.GreenLapse.Abstract.Testing
import Curvature.Exterior.GreenLapse.Abstract.Moments

/-!
# Separated nonnegative unit sources

For `st:fd094-1:green-lapse`, both tests with θ² vanish by support.
The difference of the two χ pairings leaves the interaction of the
sources, bounded by the two small-set square integrals.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Exterior.GreenLapse

open Harmonic (X volumeMeasure)
open Hilbert.ManifoldEnergy (tests SobolevBound)
open Green (Source UnitSource inverse)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {S V r K : ℝ} {D : Set M} {χ θ : tests M} {q f : Source hg}
local notation "μ" => volumeMeasure hg

private theorem on_support (h : SobolevBound hg S) (f : Source hg)
    (hχ : ∀ᵐ x ∂μ, χ.val x * q x = q x) :
    (∫ x, tested (inverse h q) (inverse h f) χ x ∂μ) =
      ∫ x, f x * (inverse h q).value x ∂μ := by
  rw [(testing h q _ _).2,Green.inverse_symm h q f]
  apply integral_congr_ae
  filter_upwards [hχ] with _ hx using by rw [hx]

private theorem off_support (h : SobolevBound hg S) (q : Source hg)
    (hχ : ∀ᵐ x ∂μ, χ.val x * f x = 0) :
    (∫ x, tested (inverse h f) (inverse h q) χ x ∂μ) = 0 := by
  rw [(testing h f _ _).2]
  apply integral_eq_zero_of_ae
  filter_upwards [hχ] with _ hx using by rw [hx,zero_mul,Pi.zero_apply]

theorem separated (h : SobolevBound hg S) (hV : 0 ≤ V) (hr : 0 < r)
    (hD : MeasurableSet D) (hv : μ D ≤ ENNReal.ofReal (V*r^3))
    (hc : Cutoffs hg D r K χ θ) (hq : UnitSource q) (hf : UnitSource f)
    (hχq : ∀ᵐ x ∂μ, χ.val x * q x = q x) (hθq : ∀ᵐ x ∂μ, θ.val x * q x = 0)
    (hs : ∀ᵐ x ∂μ, x ∈ D → f x = 0) :
    (∫ x, f x * (inverse h q).value x ∂μ) ≤ 4*K^2*squareCost S V / r := by
  have hoff (b : tests M) (hb : tsupport b.val ⊆ D) :
      ∀ᵐ x ∂μ, b.val x * f x = 0 := by
    filter_upwards [hs] with x hx
    by_cases hz : x ∈ D
    · rw [hx hz,mul_zero]
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hb h)),zero_mul]
  let U := inverse h q
  let W := inverse h f
  obtain ⟨hu,bu⟩ := unit_square h hV hr hv hq
  obtain ⟨hw,bw⟩ := unit_square h hV hr hv hf
  have hi : IntegrableOn (fun x => U.value x ^ 2 + W.value x ^ 2) D μ := hu.add hw
  have h₁ := (testing h q W χ).1
  have h₂ := (testing h f U χ).1
  have h₃ := (testing h q U (testSquare θ)).1
  have h₄ := (testing h f W (testSquare θ)).1
  have hb := integral_mono (((h₁.sub h₂).sub h₃).sub h₄)
    ((hi.integrable_indicator hD).const_mul (2 * (K/r)^2)) (hc.combination U W)
  rw [integral_sub' ((h₁.sub h₂).sub h₃) h₄,integral_sub' (h₁.sub h₂) h₃,integral_sub' h₁ h₂] at hb
  dsimp only [U,W] at hb
  rw [on_support h f hχq,off_support h q (hoff χ hc.supportχ),square_test_zero h hθq,
    square_test_zero h (hoff θ hc.supportθ),sub_zero,sub_zero,sub_zero,
    integral_const_mul,integral_indicator hD,integral_add hu hw] at hb
  refine hb.trans ((mul_le_mul_of_nonneg_left (add_le_add bu bw) (by positivity)).trans_eq ?_)
  field_simp
  ring

end Curvature.Exterior.GreenLapse
