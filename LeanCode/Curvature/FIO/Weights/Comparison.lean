import Curvature.FIO.Weights.Domain
import Curvature.Sobolev.Operators

/-!
# Comparing each extension with the same base bijection

Lemma 26.6 (`fio:weights`). Both the original comparison and the
comparison in the sum coordinate use the same perturbation argument.
The first-order error is first bounded on the image of the annular
core under multiplication by one plus the radius.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Ring
noncomputable section

namespace Curvature.FIO.Weights
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

private theorem invertible_sum (D : H →L[ℂ] H) (hD : ‖D‖ < 1) :
    Function.Bijective (1 + D : H →L[ℂ] H) := by
  obtain ⟨_,_,hl,hr,_⟩ := Sobolev.neumann D hD
  have hi : Function.LeftInverse (⇑(1+D)⁻¹ʳ) (⇑(1+D)) := fun x => DFunLike.congr_fun hr x
  have hs : Function.RightInverse (⇑(1+D)⁻¹ʳ) (⇑(1+D)) := fun x => DFunLike.congr_fun hl x
  exact ⟨hi.injective,hs.surjective⟩

theorem comparison (e S : Core →ₗ[ℂ] H) (he : DenseRange e) (J : H →L[ℂ] H)
    (hJ : Function.Bijective J) (hl : ∀ h, ‖h‖ ≤ ‖J h‖) {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (h : ∀ u, ‖S u - J (e u)‖ ≤ c * ‖e u‖) :
    ∃ T : H ≃L[ℂ] H, (∀ u, T (e u) = S u) ∧ ∀ x, ‖T x - J x‖ ≤ c * ‖x‖ := by
  let f := S - J.toLinearMap.comp e
  obtain ⟨ha,_,hb,_⟩ := OperatorBackground.dense_extension e f he hc h
  let K := f.extendOfNorm e
  let A := ContinuousLinearEquiv.ofBijective J (LinearMap.ker_eq_bot.mpr hJ.1)
    (LinearMap.range_eq_top.mpr hJ.2)
  let D := A.symm.toContinuousLinearMap.comp K
  have hd (x) : J (D x) = K x := A.apply_symm_apply _
  have hn : ‖D‖ ≤ c := by
    refine D.opNorm_le_bound hc fun x => ?_
    exact (hl _).trans ((congrArg norm (hd x)).trans_le (hb x))
  have hi := invertible_sum D (hn.trans_lt hc')
  let B := ContinuousLinearEquiv.ofBijective (1+D) (LinearMap.ker_eq_bot.mpr hi.1)
    (LinearMap.range_eq_top.mpr hi.2)
  let T := B.trans A
  have ht (x : H) : T x = J x + K x := by
    change J (x + D x) = _
    rw [map_add,hd x]
  refine ⟨T,fun u => ?_,fun x => ?_⟩
  · have hh : K (e u) = S u - J (e u) := ha u
    rw [ht,hh,add_sub_cancel]
  rw [ht,add_sub_cancel_left]
  exact hb x

theorem weighted_comparison (J : H →L[ℂ] H) (S : Core →ₗ[ℂ] X₁)
    (h₀ : ∀ h, ‖value (S h) - J (base h)‖ ≤ 1/4 * ‖base h‖)
    (h₁ : ∀ h, ‖radius (S h) - J (base (scale h))‖ ≤ 1/4 * ‖base (scale h)‖) (h : Core) :
    ‖weight (S h) - J (weightedCore h)‖ ≤ 1/2 * ‖weightedCore h‖ := by
  have hv : ‖base h‖ ≤ ‖weightedCore h‖ := Spectral.value_le (graph h)
  have hr : ‖base (scale h)‖ ≤ ‖weightedCore h‖ := Spectral.radius_le (graph h)
  rw [weight_apply,weightedCore_eq,map_add,add_sub_add_comm]
  refine (norm_add_le ..).trans ?_
  rw [← weightedCore_eq]
  linarith only [h₀ h,h₁ h,hv,hr]

end Curvature.FIO.Weights
