import Curvature.Interpolation.Lower

/-!
# Comparing quadratic interpolation norms on a common dense core

For `st:fd112-2:frame` the two order-one spaces come from
different Hilbert closures. A dense family of original tests
suffices to compare their K-functionals. No assumption of finite
fractional norm is needed.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Energy

open Interpolation (Pair inclusion)

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Nonempty ι]

theorem K_dense (j : F →L[ℝ] E) (hj : Function.Injective j) {v : ι → F}
    (hd : DenseRange v) (u : E) {r : ℝ} (hr : 0 < r) :
    (inclusion j.toLinearMap hj).K r u =
      ⨅ i, Pair.cost r (u - j (v i)) (v i) := by
  let P := inclusion j.toLinearMap hj
  let f (z : F) := Pair.cost r (u - j z) z
  have hc : Continuous f := by unfold f Pair.cost; fun_prop
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun i => P.K_le hr (x := u - j (v i)) (y := v i) ?_
    exact sub_add_cancel _ _
  · let a := ⨅ i, f (v i)
    have h : ∀ z, a ≤ f z := by
      refine fun z => closure_minimal ?_ (isClosed_le (continuous_const (y := a)) hc) (hd z)
      rintro _ ⟨i,rfl⟩
      exact ciInf_le (show BddBelow (range fun i => f (v i)) from
        ⟨0,forall_mem_range.mpr fun _ => Pair.cost_nonneg ..⟩) i
    refine P.le_K hr (Pair.mem_inclusion hj _) fun x y he => ?_
    change x + j y = u at he
    rw [show x = u - j y by rw [← he,add_sub_cancel_right]]
    exact h y

variable {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F']

theorem size_dense (j : F →L[ℝ] E) (hj : Function.Injective j)
    (j' : F' →L[ℝ] E') (hj' : Function.Injective j')
    {v : ι → F} {v' : ι → F'} (hd : DenseRange v) (hd' : DenseRange v') {u : E} {u' : E'}
    (h₀ : ∀ i, ‖u - j (v i)‖ = ‖u' - j' (v' i)‖)
    (h₁ : ∀ i, ‖v i‖ = ‖v' i‖) (a : ℝ) :
    (inclusion j.toLinearMap hj).size a u =
      (inclusion j'.toLinearMap hj').size a u' := by
  have he (r : ℝ) : (inclusion j.toLinearMap hj).K r u = (inclusion j'.toLinearMap hj').K r u' := by
    by_cases hr : 0 < r
    · rw [K_dense j hj hd u hr,K_dense j' hj' hd' u' hr]
      exact iInf_congr fun i => by rw [Pair.cost,Pair.cost,h₀ i,h₁ i]
    simp [Pair.K,hr]
  unfold Pair.size Pair.weighted
  simp only [he]

end Curvature.Optical.Bootstrap.Energy
