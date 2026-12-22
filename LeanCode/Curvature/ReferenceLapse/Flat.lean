import Curvature.Analysis.CalderonZygmund.Strong
import Curvature.Sobolev.ScalarEnergy

/-!
# The flat energy space and the constants of the chart tolerance

Lemma `st:reference-lapse:differentiated:flat`. Compact smooth functions are dense in
the scalar energy space, with the Sobolev constant of the homogeneous completion.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff
noncomputable section

namespace Curvature.ReferenceLapse

open scoped Sobolev.Homogeneous
open Sobolev (ScalarEnergy S₃ classicalGradient)
open Sobolev.Homogeneous (Test Space ι)

/-- A compact smooth function as an element of the energy space. -/
def test (φ : Test ℝ) : ScalarEnergy :=
  ScalarEnergy.realize.toLinearMap.rangeRestrict (ι ℝ φ)

theorem test_value (φ : Test ℝ) : ⇑(ScalarEnergy.value (test φ)) =ᵐ[volume] φ := by
  have h : ScalarEnergy.value (test φ) = Sobolev.Homogeneous.testValue ℝ φ :=
    Sobolev.Homogeneous.J_ι ℝ φ
  rw [h]
  exact Sobolev.Homogeneous.testValue_ae ℝ φ

theorem test_gradient (φ : Test ℝ) :
    ⇑(ScalarEnergy.gradient (test φ)) =ᵐ[volume] classicalGradient φ :=
  Sobolev.Homogeneous.testGradient_ae ℝ φ

theorem test_dense : DenseRange test := by
  have hc : Continuous fun x : Space ℝ ℝ => ScalarEnergy.realize.toLinearMap.rangeRestrict x :=
    ScalarEnergy.realize.continuous.subtype_mk _
  exact (LinearMap.surjective_rangeRestrict _).denseRange.comp (Sobolev.Homogeneous.ι_dense ℝ) hc

/-- The Sobolev bound with constant `S₃ = 4 / √3`. -/
theorem six (u : ScalarEnergy) :
    ‖ScalarEnergy.value u‖ ≤ S₃ * ‖ScalarEnergy.gradient u‖ ∧ S₃ = 4 / √3 :=
  ⟨ScalarEnergy.value_le u,rfl⟩

/-- The constant of the chart tolerance, used at `3/2`, `2` and `3`. -/
def H (p : ℝ) : ℝ := Elliptic.CZ.C p

/-- The constant of the array estimate, used at `2` and `3`. -/
def Q (p : ℝ) : ℝ := 3 * H p

theorem one_le_H (p : ℝ) : 1 ≤ H p := Elliptic.CZ.one_le_C p
theorem H_pos (p : ℝ) : 0 < H p := zero_lt_one.trans_le (one_le_H p)
theorem Q_pos (p : ℝ) : 0 < Q p := mul_pos three_pos (H_pos p)

/-- The second derivatives of a compact smooth function. -/
theorem hessian_le {p : ℝ} (hp : 1 < p) {u : Sobolev.Domain 3 → ℂ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) :
    eLpNorm (Elliptic.CZ.hessian u) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (H p) * eLpNorm (Elliptic.CZ.laplacian u) (ENNReal.ofReal p) volume :=
  Elliptic.CZ.euclidean_W2p hp hu hc

end Curvature.ReferenceLapse
