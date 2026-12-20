import Curvature.Harmonic.MetricChange.Jets
import Curvature.Harmonic.MetricChange.Geometry

/-!
# Recovering metric derivatives from the forward composition

In `st:fd019-3:metric-change`, evaluate the chain rule on the preimages
of coordinate vectors. Their lengths are bounded by the same K as in the
Jacobian assumptions. The correction at second order contains a single
first derivative of the Jacobian.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.MetricChange

open Extension.Ball.Density
open RicciCoordinates (Mat)

variable {F P : X → Mat 3} {Y : X → X} {x : X} {K a b c : ℝ}

theorem Bounds.congr (hp : Bounds P x K a b c) (he : F =ᶠ[𝓝 x] P) :
    Bounds F x K a b c := by
  have hd : fderiv ℝ F =ᶠ[𝓝 x] fderiv ℝ P :=
    he.eventuallyEq_nhds.mono fun _ hy => hy.fderiv_eq
  refine ⟨hp.smooth.congr_of_eventuallyEq he, ?_, fun v hv => ?_, fun v w hv hw => ?_⟩
  · rw [he.eq_of_nhds]; exact hp.value
  · rw [hd.eq_of_nhds]; exact hp.grad v hv
  · unfold H
    erw [hd.fderiv_eq (𝕜 := ℝ)]
    exact hp.hess v w hv hw

theorem second_map_bound (hY : ContDiffAt ℝ ∞ Y x) {v w : X} (hv : ‖v‖ ≤ K) (hw : ‖w‖ ≤ K) :
    ‖H Y x v w‖ ≤ ‖D₁ (jac Y) x‖ * K * K := by
  have he : fderiv ℝ (jac Y) x v = matrixOf (H Y x v) :=
    DFunLike.congr_fun (matrixOf.hasFDerivAt.comp x (df' hY).hasFDerivAt).fderiv v
  have h₁ : ‖H Y x v‖ ≤ ‖D₁ (jac Y) x‖ * K := by
    have hn : ‖H Y x v‖ ≤ ‖matrixOf (H Y x v)‖ := by
      simpa only [operator_matrixOf] using opNorm_le_frobenius (matrixOf (H Y x v))
    rw [← he] at hn
    exact hn.trans ((norm_apply_le_first _ _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _)))
  exact (H Y x v).le_of_opNorm_le_of_le h₁ hw

/-- After applying the chain rule with inverse directions, recover the
Euclidean array norms by summing three entries and nine ordered entries. -/
theorem Bounds.recover (hp : Bounds (F ∘ Y) x K a b c)
    (hF : ContDiffAt ℝ ∞ F (Y x)) (hY : ContDiffAt ℝ ∞ Y x)
    (hi : (fderiv ℝ Y x).IsInvertible) (hk : ‖(fderiv ℝ Y x).inverse‖ ≤ K) :
    ‖D₁ F (Y x)‖ ≤ 3*b ∧
    ‖D₂ F (Y x)‖ ≤ 3*(c + 3*b*(‖D₁ (jac Y) x‖*K*K)) := by
  let v (i : Fin 3) := (fderiv ℝ Y x).inverse (Sobolev.axis i)
  have hv (i) : ‖v i‖ ≤ K := by
    simpa [Sobolev.norm_axis] using (fderiv ℝ Y x).inverse.le_of_opNorm_le hk (Sobolev.axis i)
  have he (i) : fderiv ℝ Y x (v i) = Sobolev.axis i := hi.self_apply_inverse _
  have hb : 0 ≤ b := (norm_nonneg _).trans (hp.grad (v 0) (hv 0))
  have hc : 0 ≤ c := (norm_nonneg _).trans (hp.hess (v 0) (v 0) (hv 0) (hv 0))
  have hK := (norm_nonneg _).trans hk
  have h₁ (i : Fin 3) : ‖D₁ F (Y x) i‖ ≤ b := by
    have h := hp.grad (v i) (hv i)
    erw [fderiv_comp _ (df hF) (df hY), ContinuousLinearMap.comp_apply, he] at h
    exact h
  have h₁' : ‖D₁ F (Y x)‖ ≤ 3*b := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Sobolev.gradient_norm_sq]
    calc
      _ ≤ ∑ _ : Fin 3, b^2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (h₁ i) _
      _ ≤ (3*b)^2 := by simp; nlinarith [sq_nonneg b]
  refine ⟨h₁', ?_⟩
  suffices hh : ∀ i j : Fin 3,
      ‖D₂ F (Y x) i j‖ ≤ c + 3*b*(‖D₁ (jac Y) x‖*K*K) by
    simpa only [Nat.cast_ofNat] using!
      block_le (by positivity) (fun i j => D₂ F (Y x) i j) hh
  intro i j
  have ht := H_comp hF hY (v i) (v j)
  rw [he, he] at ht
  change ‖H F (Y x) (Sobolev.axis i) (Sobolev.axis j)‖ ≤ _
  rw [← sub_eq_of_eq_add' ht]
  exact (norm_sub_le _ _).trans (add_le_add (hp.hess _ _ (hv i) (hv j))
    ((norm_apply_le_first _ _).trans (mul_le_mul h₁' (second_map_bound hY (hv i) (hv j))
      (norm_nonneg _) (by positivity))))

end Curvature.Harmonic.MetricChange
