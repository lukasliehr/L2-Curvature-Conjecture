import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Parabolic background on calculus

Remark 20.3, `st:parabolic:background`. A bounded bilinear map is represented
by its curried continuous linear map. The derivative field is itself a
continuous linear map on the product with the maximum norm.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff NNReal

namespace Curvature.Parabolic

/-- `bg:019:6`. The point and the bound use the same contraction constant. -/
theorem contraction {S : Type*} [MetricSpace S] [Nonempty S] [CompleteSpace S]
    {K : ℝ≥0} {Ψ : S → S} (hK : K < 1) (hΨ : LipschitzWith K Ψ) :
    ∃ x₀, Ψ x₀ = x₀ ∧ (∀ x, Ψ x = x → x = x₀) ∧
      ∀ x n, dist (Ψ^[n] x) x₀ ≤ dist x (Ψ x) * (K : ℝ) ^ n / (1 - K) := by
  have hc : ContractingWith K Ψ := ⟨hK, hΨ⟩
  exact ⟨hc.fixedPoint Ψ, hc.fixedPoint_isFixedPt, fun _ => hc.fixedPoint_unique,
    hc.apriori_dist_iterate_fixedPoint_le⟩

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

section Bilinear

variable (B : E →L[ℝ] F →L[ℝ] G)

/-- `st:parabolic:bg-calculus`. -/
theorem bilinear_smooth : ContDiff ℝ ∞ (fun p : E × F => B p.1 p.2) :=
  B.isBoundedBilinearMap.contDiff

theorem bilinear_derivative (p : E × F) :
    HasFDerivAt (fun x : E × F => B x.1 x.2) (B.deriv₂ p) p :=
  B.isBoundedBilinearMap.hasFDerivAt p

theorem bilinear_derivative_apply (p h : E × F) :
    B.deriv₂ p h = B h.1 p.2 + B p.1 h.2 := add_comm _ _

theorem bilinear_derivative_norm : ‖B.deriv₂‖ ≤ 2 * ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [bilinear_derivative_apply, two_mul, add_mul, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (B.le_opNorm₂ h.1 p.2).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg B))
      (le_max_left _ _) (norm_nonneg _) (by positivity)
  · exact (B.le_opNorm₂ p.1 h.2).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg B))
        (le_max_right _ _) (norm_nonneg _) (by positivity))

theorem bilinear_second_derivative (p : E × F) :
    HasFDerivAt (fderiv ℝ (fun x : E × F => B x.1 x.2)) B.deriv₂ p := by
  rw [show fderiv ℝ (fun x : E × F => B x.1 x.2) = B.deriv₂ from
    funext fun x => (bilinear_derivative B x).fderiv]
  exact B.deriv₂.hasFDerivAt

theorem bilinear_higher_derivative {m : ℕ} (hm : 3 ≤ m) :
    iteratedFDeriv ℝ m (fun x : E × F => B x.1 x.2) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm]
  funext p
  apply ContinuousMultilinearMap.ext
  intro u
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right]
  simp only [(bilinear_second_derivative B _).fderiv, iteratedFDeriv_succ_const]
  rfl

end Bilinear

theorem linear_smooth (L : E →L[ℝ] F) :
    ContDiff ℝ ∞ L ∧ ∀ x, HasFDerivAt L L x :=
  ⟨L.contDiff, fun _ => L.hasFDerivAt⟩

theorem chain_rule {x : E} {f : E → F} {g : F → G} {A : E →L[ℝ] F} {B : F →L[ℝ] G}
    (hf : HasFDerivAt f A x) (hg : HasFDerivAt g B (f x)) :
    HasFDerivAt (g ∘ f) (B.comp A) x := hg.comp x hf

theorem smooth_composition {n : ℕ∞ω} {f : E → F} {g : F → G} {S : Set E} {T : Set F}
    (hf : ContDiffOn ℝ n f S) (hg : ContDiffOn ℝ n g T) (h : MapsTo f S T) :
    ContDiffOn ℝ n (g ∘ f) S := hg.comp hf h

theorem exponential_derivative (t : ℝ) : HasDerivAt Real.exp (Real.exp t) t :=
  Real.hasDerivAt_exp t

/-- `st:parabolic:bg-local-calculus`. -/
theorem proper_finite_dimensional [FiniteDimensional ℝ E] : ProperSpace E := inferInstance

theorem compact_of_closed_bounded {X : Type*} [MetricSpace X] [ProperSpace X] {K : Set X}
    (hc : IsClosed K) (hb : Bornology.IsBounded K) : IsCompact K :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨hc, hb⟩

theorem compact_maximum {X : Type*} [TopologicalSpace X] {K : Set X} {f : X → ℝ}
    (hK : IsCompact K) (hne : K.Nonempty) (hf : ContinuousOn f K) :
    ∃ x ∈ K, ∀ y ∈ K, f y ≤ f x := by
  obtain ⟨x, hx, h⟩ := hK.exists_isMaxOn hne hf
  exact ⟨x, hx, fun _ hy => h hy⟩

theorem smooth_transition :
    ContDiff ℝ ∞ Real.smoothTransition ∧
    ∀ x, Real.smoothTransition x ∈ Icc (0 : ℝ) 1 ∧
      (x ≤ 0 → Real.smoothTransition x = 0) ∧ (1 ≤ x → Real.smoothTransition x = 1) :=
  ⟨Real.smoothTransition.contDiff, fun x =>
    ⟨⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩,
      Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.one_of_one_le⟩⟩

theorem right_derivative_integral [CompleteSpace E] {a b : ℝ} {v w : ℝ → E}
    (hab : a ≤ b) (hv : ContinuousOn v (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivWithinAt v (w x) (Ioi x) x)
    (hw : IntervalIntegrable w volume a b) :
    (∫ x in a..b, w x) = v b - v a :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hv hd hw

theorem two_dimensional_volumes (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball x r) = ENNReal.ofReal (Real.pi * r ^ 2) ∧
    volume (closedBall x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  simp [ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hr, mul_comm]

end Curvature.Parabolic
