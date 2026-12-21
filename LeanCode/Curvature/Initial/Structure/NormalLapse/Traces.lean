import Curvature.Initial.Structure.NormalLapse.Evaluation
import Curvature.Initial.Structure.Reduction

/-!
# Traces against the second form, the normal and the acceleration

Lemma 53.7 (`st:PI-regx:Na-equation`). Estimate the trace of the
actual ambient covariant derivative in each of the two sources.
The residual estimate retains the curvature term from commuting
the derivatives of k.
-/

open Module Set IsManifold Manifold
open scoped ContDiff Manifold Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data
open Tensor

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M}

local notation "I" => 𝓘(ℝ,V)
local notation "N" => normal g u
local notation "∇₀" => covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric
local notation "A" => √(g p (D.alpha p) (D.alpha p))
local notation "t₀" => D.metric.tensorNorm (ofFormField D.theta p)
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

private theorem abs_trace_le {f : Fin 3 → ℝ} {C : ℝ} (h : ∀ i, |f i| ≤ C) :
    |∑ i, f i| ≤ 3 * C :=
  (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (g := fun _ => C)
    (fun i _ => h i)).trans_eq (by simp))

theorem mean_abs_le (p : M) :
    |D.mean p| ≤ 3 * D.metric.tensorNorm (ofFormField D.theta p) := by
  obtain ⟨e,he⟩ := D.ambient_frame p
  rw [mean,LinearMap.trace_eq_matrix_trace ℝ e]
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply]
  refine abs_trace_le fun i => ?_
  have hi : g p (e i) (e i) = 1 := (he i i).trans (if_pos rfl)
  have heq : e.repr (D.shape p (e i)) i = D.theta p (e i) (e i) :=
    (he.coord _ i).symm.trans (D.shape_lower p _ _)
  rw [heq]
  simpa only [hi,Real.sqrt_one,mul_one] using D.metric.form_le D.theta p (e i) (e i)

/-- Control a column of the ambient derivative without replacing the
tangential gradient by the full lapse differential. -/
theorem derivative_unit_le (hp : p ∈ U) (v : TangentSpace I p) (hv : g p v v = 1) :
    let w := D.metric.vectorDerivative N p v
    √(g p w w) ≤ t₀ + A := by
  intro w
  have ht : 0 ≤ t₀ := Real.sqrt_nonneg _
  rcases (Real.sqrt_nonneg (g p w w)).eq_or_lt with h | h
  · rw [← h]
    exact add_nonneg ht (Real.sqrt_nonneg _)
  apply le_of_mul_le_mul_right _ h
  have hi := D.metric.form_le D.theta p v w
  have hn := D.metric.abs_inner_le p v (N p)
  rw [hv,Real.sqrt_one,mul_one] at hi
  rw [hv,D.unit hp,Real.sqrt_one,one_mul] at hn
  rw [Real.mul_self_sqrt (Real.sqrt_pos.mp h).le,add_mul]
  have hw : g p w w = D.theta p v w + g p v (N p) * g p (D.alpha p) w :=
    D.derivative_pair hp _ _
  refine (le_abs_self _).trans ?_
  conv_lhs => rw [hw]
  refine (abs_add_le ..).trans (add_le_add hi ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hn).trans (D.metric.abs_inner_le p _ _)

variable (k : BilinearField 𝓘(ℝ,V) M)
local notation "K₀" => D.metric.tensorNorm (ofFormField k p)
local notation "dk" => D.metric.tensorNorm (∇₀ (ofFormField k) p)
local notation "R₀" => D.metric.tensorNorm (D.metric.ricciJetTensor 0 p)

theorem divK_alpha_le (p : M) :
    |D.divK k p (D.alpha p)| ≤ 3 * (D.metric.tensorNorm (∇₀ (ofFormField k) p) *
      √(g p (D.alpha p) (D.alpha p))) := by
  obtain ⟨e,he⟩ := D.ambient_frame p
  rw [divK,divKTensor,D.divergenceTensor_frame _ p _ e he]
  refine abs_trace_le fun i => ?_
  have hi : g p (e i) (e i) = 1 := (he i i).trans (if_pos rfl)
  simpa only [hi,Real.sqrt_one,mul_one] using
    D.metric.eval_three_le (∇₀ (ofFormField k) p) (e i) (e i) (D.alpha p)

theorem residual_normal_le (hk : RegularOn (finBasis ℝ V) ∞ (ofFormField k) U)
    (hp : p ∈ U) :
    |D.residual k p (N p)| ≤ 324 * ((t₀ + A + K₀) * dk + K₀ * R₀) := by
  have h := D.metric.oneForm_le ((oneFormEquiv _).symm (D.residual k p)) (N p)
  rw [LinearEquiv.apply_symm_apply,D.unit hp,Real.sqrt_one,mul_one] at h
  exact h.trans (D.residual_bound hk hp)

theorem sourceC_normal_le (hp : p ∈ U) :
    |D.sourceC k N p| ≤ (6 * t₀ + 4 * A) * (dk + R₀) := by
  obtain ⟨e,he⟩ := D.ambient_frame p
  have hh : 0 ≤ dk + R₀ := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h₁ := D.combined_le k hp (N p) (N p)
  have h₂ := D.combined_le k hp (D.alpha p) (N p)
  rw [D.unit hp,Real.sqrt_one,mul_one,mul_one] at h₁
  rw [D.unit hp,Real.sqrt_one,mul_one] at h₂
  have h₃ (i : Fin 3) : |D.combined k p (e i) (D.metric.vectorDerivative N p (e i))| ≤
      (dk + R₀) * (t₀ + A) := by
    have hu : g p (e i) (e i) = 1 := (he i i).trans (if_pos rfl)
    have h := D.combined_le k hp (e i) (D.metric.vectorDerivative N p (e i))
    rw [hu,Real.sqrt_one,mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (D.derivative_unit_le hp _ hu) hh)
  rw [D.sourceC_frame k N p e he]
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) (abs_trace_le h₃)).trans ?_)
  rw [abs_mul,abs_neg]
  refine (add_le_add (add_le_add (mul_le_mul (D.mean_abs_le p) h₁ (abs_nonneg _)
    ((abs_nonneg _).trans (D.mean_abs_le p))) h₂) le_rfl).trans_eq ?_
  ring

end Curvature.Initial.LocalLevels.Data
