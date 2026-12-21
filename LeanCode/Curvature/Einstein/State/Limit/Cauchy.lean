import Curvature.Einstein.State.Limit.Interpolation
import Curvature.Wave.Convergence.Uniform

/-!
# The Cauchy property at all spatial orders

For `st:fd029-3:iteration-limit`, the ratio 1/3 gives the Cauchy
property in the continuous order-zero path space. At each higher
order a uniform bound only one order above suffices for interpolation.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Einstein.Iteration

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {I : Set ℝ} {k : ℕ∞} {u : ℕ → Field V}
    (hu : ∀ n, Curve I k (u n))
    (hcontract : ∀ n : ℕ, pathSize I 0 (u (n+2) - u (n+1)) ≤
      pathSize I 0 (u (n+1) - u n) / 3)
    (hb : ∀ m : ℕ, ∃ B : ℝ, ∀ n, pathSize I (m+1) (u n) ≤ B)

include hcontract in
omit [FiniteDimensional ℝ V] in
theorem geometric_step (n : ℕ) :
    pathSize I 0 (u (n+1) - u n) ≤ pathSize I 0 (u 1 - u 0) * (1/3:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (hcontract n).trans ((div_le_div_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_)
    rw [pow_succ]
    ring

include hcontract in
theorem zero_cauchy (hc : IsCompact I) (hi : I.Nonempty) :
    UniformCauchySeqOn (fun n => (hu n).atOrder 0) atTop I := by
  letI : CompactSpace I := isCompact_iff_compactSpace.mp hc
  let w (n : ℕ) : C(I,Order V 0) :=
    ⟨_,((hu n).regular 0).continuousOn.restrict⟩
  let C₀ := pathSize I 0 (u 1 - u 0)
  have hn : 0 ≤ C₀ := pathSize_nonneg hi _ _
  have hseq : CauchySeq w := by
    refine cauchySeq_of_le_geometric (1/3:ℝ) C₀ (by norm_num) fun n => ?_
    apply (ContinuousMap.dist_le (mul_nonneg hn (pow_nonneg (by norm_num) n))).mpr
    intro t
    rw [dist_comm,dist_eq_norm]
    have h := ((hu (n+1)).size_sub_comparison (hu n) 0 t.property).2
    rw [pow_zero,one_mul] at h
    exact h.trans ((((hu (n+1)).sub (hu n)).size_le_pathSize hc _ t.property).trans
      (geometric_step hcontract n))
  refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hseq ε hε
  exact ⟨N,fun n hn m hm t ht =>
    (ContinuousMap.dist_apply_le_dist (f := w n) (g := w m) ⟨t,ht⟩).trans_lt (hN n hn m hm)⟩

private theorem interpolation_continuity {ε : ℝ} (hε : 0 < ε) (m : ℕ) (B : ℝ) :
    ∃ δ > 0, ∀ x : ℝ, 0 ≤ x → x < δ →
      x ^ (1 / ((m:ℝ)+1)) * B ^ ((m:ℝ) / (m+1)) < ε := by
  have hp : (0:ℝ) < 1 / ((m:ℝ)+1) := by positivity
  have hc : ContinuousAt (fun x : ℝ =>
      x ^ (1 / ((m:ℝ)+1)) * B ^ ((m:ℝ) / (m+1))) 0 :=
    (Real.continuous_rpow_const hp.le).continuousAt.mul continuousAt_const
  obtain ⟨δ,hδ,he⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨δ,hδ,fun x hx h => ?_⟩
  have h₁ := he (show dist x 0 < δ by rwa [Real.dist_0_eq_abs,abs_of_nonneg hx])
  rw [Real.zero_rpow hp.ne',zero_mul,Real.dist_0_eq_abs] at h₁
  exact (le_abs_self _).trans_lt h₁

include hcontract hb in
theorem all_orders_cauchy (hc : IsCompact I) (hi : I.Nonempty) (m : ℕ) :
    UniformCauchySeqOn (fun n => (hu n).atOrder m) atTop I := by
  obtain ⟨B,hB⟩ := hb m
  have hhigh (n : ℕ) (t : ℝ) (ht : t ∈ I) :
      ‖(hu n).atOrder (m+1) t‖ ≤ 2^(m+1) * B :=
    ((hu n).size_comparison _ ht).2.trans (mul_le_mul_of_nonneg_left
      (((hu n).size_le_pathSize hc _ ht).trans (hB n)) (by positivity))
  refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,he⟩ := interpolation_continuity hε m (2^(m+1)*B + 2^(m+1)*B)
  obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp (zero_cauchy hu hcontract hc hi) δ hδ
  refine ⟨N,fun n hn l hl t ht => ?_⟩
  rw [dist_eq_norm]
  have hlo := hN n hn l hl t ht
  rw [dist_eq_norm] at hlo
  have hhi := (norm_sub_le _ _).trans (add_le_add (hhigh n t ht) (hhigh l t ht))
  refine ((hu n).interpolate_sub (hu l) m ht).trans_lt ?_
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) hhi (by positivity : 0 ≤ (m:ℝ)/(m+1)))
    (Real.rpow_nonneg (norm_nonneg _) _)).trans_lt (he _ (norm_nonneg _) hlo)

end Curvature.Einstein.Iteration
