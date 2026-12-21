import Curvature.Geometry.Bochner.Norm
import Curvature.Geometry.Time.Basic
import Curvature.Measure.Coarea.Background.Interval

/-!
# Comparison on arbitrary intervals

Part 20, `st:classical-assembly:metric-comparison`. The time argument
only uses continuity of each quadratic form and its evolution at
interior times. In particular it applies unchanged at a singleton,
on a half-open interval and in either time direction.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.ClassicalLapse

section Interval
variable {J : Set ℝ} {a b C : ℝ} {f : ℝ → ℝ}

private theorem variation_of_lt (hJ : OrdConnected J) (hf : ContinuousOn f J)
    (hd : ∀ t ∈ interior J, ∃ d : ℝ, HasDerivAt f d t ∧ |d| ≤ C)
    (ha : a ∈ J) (hb : b ∈ J) (hab : a < b) : |f b - f a| ≤ C * |b-a| := by
  have hh : Icc a b ⊆ J := hJ.out ha hb
  have hi : Ioo a b ⊆ interior J := interior_maximal (Ioo_subset_Icc_self.trans hh) isOpen_Ioo
  obtain ⟨x,hx,he⟩ := Coarea.mean_value hab (hf.mono hh)
    (fun t ht => (hd t (hi ht)).choose_spec.1.differentiableAt.differentiableWithinAt)
  obtain ⟨d,hder,hb'⟩ := hd x (hi hx)
  rw [he,hder.deriv,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right hb' (abs_nonneg _)

theorem variation (hJ : OrdConnected J) (hf : ContinuousOn f J)
    (hd : ∀ t ∈ interior J, ∃ d : ℝ, HasDerivAt f d t ∧ |d| ≤ C)
    (ha : a ∈ J) (hb : b ∈ J) : |f b - f a| ≤ C * |b-a| := by
  rcases lt_trichotomy a b with h|rfl|h
  · exact variation_of_lt hJ hf hd ha hb h
  · simp
  · rw [abs_sub_comm,abs_sub_comm b]
    exact variation_of_lt hJ hf hd hb ha h

theorem positive_comparison (hJ : OrdConnected J) (hf : ContinuousOn f J)
    (hp : ∀ t ∈ J, 0 < f t)
    (hd : ∀ t ∈ interior J, ∃ d : ℝ, HasDerivAt f d t ∧ |d| ≤ C * f t)
    (ha : a ∈ J) (hb : b ∈ J) :
    Real.exp (-(C * |b-a|)) * f a ≤ f b ∧ f b ≤ Real.exp (C * |b-a|) * f a := by
  have hlog : ContinuousOn (fun t => Real.log (f t)) J :=
    hf.log (fun t ht => (hp t ht).ne')
  have hd' (t) (ht : t ∈ interior J) :
      ∃ d : ℝ, HasDerivAt (fun u => Real.log (f u)) d t ∧ |d| ≤ C := by
    have hpos := hp t (interior_subset ht)
    obtain ⟨d,hder,hd⟩ := hd t ht
    refine ⟨_,hder.log hpos.ne',?_⟩
    rwa [abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
  have he := abs_le.mp (variation hJ hlog hd' ha hb)
  have hl := Real.exp_le_exp.mpr (le_sub_iff_add_le.mp he.1)
  have hu := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp he.2)
  rw [Real.exp_add,Real.exp_log (hp a ha),Real.exp_log (hp b hb)] at hl hu
  exact ⟨hl,hu⟩

end Interval

section Geometry
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I" => 𝓘(ℝ,E)

/-- The contraction estimate for an arbitrary real bilinear form.
In particular no choice of orthonormal frame enters the constant. -/
theorem quadratic_bound {G : BilinearField I M} (h : IsRiemannian I G)
    (k : BilinearField I M) (x : M) (v : TangentSpace I x) :
    |k x v v| ≤ h.tensorNorm (Tensor.ofFormField k x) * G x v v := by
  letI := tangent_finite I x
  obtain ⟨b,hb⟩ := h.exists_ortho x
  let a := fun i => b.repr v i
  have hg : G x v v = ∑ i, a i ^ 2 := by
    conv_lhs => rw [← b.sum_repr v]
    have he (i j) : G x (b i) (b j) = if i = j then 1 else 0 := hb i j
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,he,mul_ite,mul_one,mul_zero,
      Fintype.sum_ite_eq',a,sq]
  have hk : h.tensorNorm (Tensor.ofFormField k x) ^ 2 = ∑ i, ∑ j, k x (b i) (b j) ^ 2 := by
    rw [Bochner.tensorNorm_sq,Tensor.metricPair_ortho (b := b) (fun i j => hb i j),
      Bochner.sum_rank_two]
    simp only [Tensor.components_eq_evaluate,Tensor.ofFormField,Tensor.ofBilinear_apply,sq]
    rfl
  let d := fun ij : Fin (finrank ℝ E) × Fin (finrank ℝ E) => a ij.1 * a ij.2
  let u := fun ij : Fin (finrank ℝ E) × Fin (finrank ℝ E) => k x (b ij.1) (b ij.2)
  have he : k x v v = ∑ ij, u ij * d ij := by
    conv_lhs => rw [← b.sum_repr v]
    rw [Fintype.sum_prod_type]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,u,d,a,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hn : 0 ≤ G x v v := by rw [hg]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht : 0 ≤ h.tensorNorm (Tensor.ofFormField k x) := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg ht hn)
  rw [sq_abs,mul_pow,he,hk,hg]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u d).trans_eq ?_
  have hh : ∑ ij, d ij ^ 2 = (∑ i, a i ^ 2) ^ 2 := by
    rw [Fintype.sum_prod_type,sq (∑ i, a i ^ 2),Finset.sum_mul]
    simp only [d,mul_pow,Finset.mul_sum]
  rw [hh,Fintype.sum_prod_type]

theorem flow_comparison {J : Set ℝ} {s₀ s b K : ℝ}
    {G k : ℝ → BilinearField 𝓘(ℝ,E) M} {n : ℝ → M → ℝ}
    (hJ : OrdConnected J) (hs₀ : s₀ ∈ J)
    (hg : ∀ t : ℝ, t ∈ J → IsRiemannian I (G t)) (hb : 0 ≤ b) (_hK : 0 ≤ K)
    (hn : ∀ t : ℝ, t ∈ J → ∀ x : M, |n t x| ≤ b)
    (hk : ∀ (t : ℝ) (ht : t ∈ J) (p : M),
      (hg t ht).tensorNorm (Tensor.ofFormField (k t) p) ≤ K)
    (hc : ∀ (p : M) (w : TangentSpace I p), ContinuousOn (fun t => G t p w w) J)
    (hd : ∀ (t : ℝ), t ∈ interior J → ∀ (p : M) (w : TangentSpace I p),
      HasDerivAt (fun u => G u p w w) (-2 * n t p * k t p w w) t)
    (hs : s ∈ J) (x : M) (v : TangentSpace I x) :
    Real.exp (-(2*b*K*|s-s₀|)) * G s₀ x v v ≤ G s x v v ∧
      G s x v v ≤ Real.exp (2*b*K*|s-s₀|) * G s₀ x v v := by
  by_cases hv : v = 0
  · simp [hv]
  have hp (t) (ht : t ∈ J) := (hg t ht).positive x v hv
  refine positive_comparison (C := 2*b*K) hJ (hc x v) hp ?_ hs₀ hs
  intro t ht
  have h := interior_subset ht
  refine ⟨_,hd t ht x v,?_⟩
  have ht' := (quadratic_bound (hg t h) (k t) x v).trans
    (mul_le_mul_of_nonneg_right (hk t h x) (hp t h).le)
  rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc (2*b)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hn t h x) (by norm_num))
    ht' (abs_nonneg _) (by positivity)

end Geometry
end Curvature.ClassicalLapse
