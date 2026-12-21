import Curvature.Weighted.Euclidean.Algebra

/-!
# Weighted L² estimate for the Hessian

The error terms in the squared estimate have the same factor as
the difference of squares. Positivity or a separate zero case
gives the bound before passing to the full radial weight.

See `sc:weighted-elliptic:euclidean`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Euclidean

open Sobolev Sobolev.Homogeneous Elliptic.QuotientEnergy


variable {u : Energy} {f : X → ℝ} {H : X → Hess}

private theorem integral_norm_product {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {v : X → E} {w : X → F} (hv : MemLp v 2 volume) (hw : MemLp w 2 volume) :
    (∫ x, ‖v x‖ * ‖w x‖) ≤ n₂ v * n₂ w := by
  let V := hv.norm.toLp _
  let W := hw.norm.toLp _
  have he : (∫ x, ‖v x‖ * ‖w x‖) = ⟪V,W⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.norm.coeFn_toLp,hw.norm.coeFn_toLp] with x hx hy
    rw [Real.inner_apply,show V x = ‖v x‖ from hx,show W x = ‖w x‖ from hy,mul_comm]
  rw [he]
  refine (real_inner_le_norm V W).trans_eq ?_
  unfold V W n₂
  rw [Lp.norm_toLp,Lp.norm_toLp,eLpNorm_norm,eLpNorm_norm]

private theorem sq_to_linear {x y d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (h : x ^ 2 ≤ y ^ 2 + 2 * (d * y + d * x)) : x ≤ y + 2 * d := by
  rcases (add_nonneg hx hy).eq_or_lt with he|hl
  · linarith
  apply le_of_mul_le_mul_left _ hl
  nlinarith only [h]

namespace Regular

variable (h : Regular u f H) (hf : MemLp f 2 volume) {N : ℝ}
include h hf

private theorem residual_integral (hN : 0 < N) (i : Fin 3) :
    let R := fun x => residual (truncate N x) (classicalGradient (truncate N) x)
      (u.gradient x) (H x) (f x) i
    Integrable R volume ∧ (∫ x, R x) = 0 := by
  intro R
  obtain ⟨v,hv⟩ := h.test hN i
  let L := fun x => ⟪H x i,v.gradient x⟫ - f x * v.gradient x i
  have he : R =ᵐ[volume] L := by
    filter_upwards [hv] with x hx
    unfold R L residual
    rw [hx]
  have h₁ := pair_integrable (h.mem.eval_piLp i) (Lp.memLp v.gradient)
  have h₂ : Integrable (fun x => f x * v.gradient x i) volume :=
    hf.integrable_mul ((Lp.memLp v.gradient).eval_piLp i)
  refine ⟨(h₁.sub h₂).congr he.symm,?_⟩
  rw [integral_congr_ae he]
  unfold L
  rw [integral_sub h₁ h₂,h.identity i v,sub_self]

theorem truncated (hN : 0 < N) :
    n₂ (truncate N • H) ≤ n₂ (truncate N • f) + 2 * n₂ u.gradient := by
  let m := truncate N
  let G := ⇑u.gradient
  let d := classicalGradient m
  let R (i : Fin 3) (x : X) := residual (m x) (d x) (G x) (H x) (f x) i
  have hr (i : Fin 3) : Integrable (R i) volume ∧ (∫ x, R i x) = 0 :=
    h.residual_integral hf hN i
  have hi : Integrable (fun x => ∑ i, R i x) volume :=
    integrable_finsetSum _ fun i _ => (hr i).1
  have hz : (∫ x, ∑ i, R i x) = 0 := by
    rw [integral_finsetSum _ (fun i _ => (hr i).1)]
    exact Finset.sum_eq_zero fun i _ => (hr i).2
  have hG : MemLp G 2 volume := Lp.memLp _
  have hm : MemLp (m • H) 2 volume := truncate_mem hN h.mem
  have hmf : MemLp (m • f) 2 volume := truncate_mem hN hf
  have h₁ := (memLp_two_iff_integrable_sq_norm hm.1).mp hm
  have h₂ := (memLp_two_iff_integrable_sq_norm hmf.1).mp hmf
  have h₃ : Integrable (fun x => ‖G x‖ * ‖(m • f) x‖) volume := hG.norm.integrable_mul hmf.norm
  have h₄ : Integrable (fun x => ‖G x‖ * ‖(m • H) x‖) volume := hG.norm.integrable_mul hm.norm
  have he := integral_mono_ae h₁ ((h₂.add ((h₃.add h₄).const_mul 2)).add hi)
    (h.trace.mono fun x hx => pointwise_estimate (truncate_gradient hN x) (m := m x)
      (G x) (H := H x) (f := f x) hx)
  simp only [Pi.add_apply] at he
  erw [integral_add (h₂.add ((h₃.add h₄).const_mul _)) hi,hz,add_zero,
    integral_add h₂ ((h₃.add h₄).const_mul _),integral_const_mul,
    integral_add h₃ h₄,← Sobolev.eLpNorm_two_sq hm,← Sobolev.eLpNorm_two_sq hmf] at he
  apply sq_to_linear (n₂_nonneg _) (n₂_nonneg _) (n₂_nonneg _)
  exact he.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add (integral_norm_product hG hmf) (integral_norm_product hG hm)) (by norm_num)) _)

omit hf in
theorem weighted (hw : MemLp (weight • f) 2 volume) :
    MemLp (weight • H) 2 volume ∧ n₂ (weight • H) ≤ n₂ (weight • f) + 2 * ‖u‖ := by
  let C := n₂ (weight • f) + 2 * ‖u‖
  have hc : 0 ≤ C := add_nonneg (n₂_nonneg _) (by positivity)
  have hf := source_memLp hw
  let m := fun n : ℕ => truncate (n+1)
  have hm (n) : MemLp (m n • H) 2 volume := truncate_mem (by positivity) h.mem
  have hb (n : ℕ) : eLpNorm (m n • H) 2 volume ≤ ENNReal.ofReal C := by
    have hN : 0 < (n : ℝ) + 1 := by positivity
    have hh : n₂ (m n • f) ≤ n₂ (weight • f) := by
      apply ENNReal.toReal_mono hw.2.ne
      apply eLpNorm_mono
      intro x
      change ‖m n x • f x‖ ≤ ‖weight x • f x‖
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (truncate_bounds hN x).1.le,
        Real.norm_of_nonneg (weight_pos x).le]
      exact mul_le_mul_of_nonneg_right (truncate_bounds hN x).2.1 (norm_nonneg _)
    rw [← ENNReal.toReal_le_toReal (hm n).2.ne ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hc]
    have hg : n₂ u.gradient = ‖u‖ := (Lp.norm_def u.gradient).symm.trans u.norm_gradient
    exact (h.truncated hf hN).trans (add_le_add hh (by rw [hg]))
  have ht : ∀ᵐ x ∂volume, Tendsto (fun n => (m n • H) x) atTop (𝓝 ((weight • H) x)) :=
    .of_forall fun x => (truncate_limit x).smul (tendsto_const_nhds (x := H x))
  have h₀ : eLpNorm (weight • H) 2 volume ≤ ENNReal.ofReal C := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hm n).1) _ ht).trans ?_
    exact liminf_le_of_le ⟨0,by simp⟩ fun z hz => by
      obtain ⟨n,hn⟩ := hz.exists
      exact hn.trans (hb n)
  refine ⟨⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hm n).1) ht,
    h₀.trans_lt ENNReal.ofReal_lt_top⟩,?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₀).trans (ENNReal.toReal_ofReal hc).le

end Regular
end Curvature.Weighted.Euclidean
