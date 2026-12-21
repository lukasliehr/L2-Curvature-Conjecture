import Curvature.Graph.JetBound.Basic

/-!
# Composition at moving centres and weighted bilinear products

In the composition bound only the positive derivatives of the inner
map are needed. This permits unbounded spatial labels. The norm on
the target of the outer map may carry a different factor at each
label, including a zero factor.
-/

open Filter Set Finset
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Graph
variable {ι E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]


namespace JetBound
variable {n : ℕ} {x : ι → E} {w v : ι → ℝ} {u : ι → E → F} {f : ι → F → G}

theorem comp_of_derivatives (hf : JetBound n (fun i => u i (x i)) w f)
    (hu : ∀ i, ContDiffAt ℝ ∞ (u i) (x i)) {D : ℝ} (hd : 1 ≤ D)
    (hb : ∀ i, ∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k (u i) (x i)‖ ≤ D) :
    JetBound n x w (fun i => f i ∘ u i) := by
  obtain ⟨C,hc,h⟩ := hf.uniform
  refine ⟨fun i => (hf.smooth i).comp _ (hu i),hf.nonneg,fun k hk => ?_⟩
  have hc' := zero_le_one.trans hc
  have hd' := zero_le_one.trans hd
  refine ⟨(Fintype.card (OrderedFinpartition k) : ℝ) * D^k * 1^k * C,by positivity,fun i => ?_⟩
  rw [mul_assoc]
  exact Calculus.chain_scale_bound ((hf.smooth i).of_le (finite k)) ((hu i).of_le (finite k))
    hd le_rfl (mul_nonneg hc' (hf.nonneg i)) (fun j hj => h i j (hj.trans hk))
    (fun j hj hj' => (hb i j hj (hj'.trans hk)).trans_eq (mul_one D).symm)

theorem comp (hf : JetBound n (fun i => u i (x i)) w f)
    (hu : JetBound n x (fun _ => 1) u) : JetBound n x w (fun i => f i ∘ u i) := by
  obtain ⟨D,hd,h⟩ := hu.uniform
  exact hf.comp_of_derivatives hu.smooth hd (fun i k _ hk => (h i k hk).trans_eq (mul_one D))

theorem comp_succ (hf : JetBound (n+1) (fun i => u i (x i)) w f)
    (hu : ∀ i, ContDiffAt ℝ ∞ (u i) (x i))
    (hd : JetBound n x (fun _ => 1) (fun i => fderiv ℝ (u i))) :
    JetBound (n+1) x w (fun i => f i ∘ u i) := by
  obtain ⟨D,hD,h⟩ := hd.uniform
  refine hf.comp_of_derivatives hu hD ?_
  rintro i (_|k) hk he
  · omega
  rw [← norm_iteratedFDeriv_fderiv]
  exact (h i k (Nat.le_of_succ_le_succ he)).trans_eq (mul_one D)

private theorem local_le {g : E → F →L[ℝ] G} {z : E → F} {y : E}
    (hg : ContDiffAt ℝ ∞ g y) (hz : ContDiffAt ℝ ∞ z y) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun p => g p (z p)) y‖ ≤
    ∑ j ∈ range (k+1), (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j g y‖ *
      ‖iteratedFDeriv ℝ (k-j) z y‖ := by
  obtain ⟨U,hu,hg'⟩ := hg.contDiffOn (finite k) (by simp)
  obtain ⟨V,hv,hz'⟩ := hz.contDiffOn (finite k) (by simp)
  obtain ⟨O,ho,hop,hy⟩ := mem_nhds_iff.mp (inter_mem hu hv)
  have he := norm_iteratedFDerivWithin_clm_apply
    (hg'.mono (ho.trans inter_subset_left)) (hz'.mono (ho.trans inter_subset_right))
      hop.uniqueDiffOn hy (le_refl (k : ℕ∞ω))
  simpa only [iteratedFDerivWithin_of_isOpen _ hop hy] using he

theorem apply {g : ι → E → F →L[ℝ] G} (hg : JetBound n x v g) (hu : JetBound n x w u) :
    JetBound n x (fun i => v i * w i) (fun i y => g i y (u i y)) := by
  obtain ⟨C,hc,h₁⟩ := hg.uniform
  obtain ⟨D,hd,h₂⟩ := hu.uniform
  have hc' := zero_le_one.trans hc
  have hd' := zero_le_one.trans hd
  refine ⟨fun i => (hg.smooth i).clm_apply (hu.smooth i),
    fun i => mul_nonneg (hg.nonneg i) (hu.nonneg i),fun k hk => ?_⟩
  refine ⟨∑ j ∈ range (k+1), (k.choose j : ℝ) * C * D,
    sum_nonneg (fun _ _ => by positivity),fun i => ?_⟩
  rw [sum_mul]
  refine (local_le (hg.smooth i) (hu.smooth i) k).trans (sum_le_sum fun j hj => ?_)
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (h₁ i j (hj'.trans hk)) (by positivity))
    (h₂ i (k-j) (by omega)) (norm_nonneg _) (mul_nonneg (by positivity)
    (mul_nonneg hc' (hg.nonneg i)))).trans_eq ?_
  ring

theorem act {g : ι → E → F →L[ℝ] G}
    (hg : JetBound n x (fun _ => 1) g) (hu : JetBound n x w u) :
    JetBound n x w (fun i y => g i y (u i y)) := by
  simpa only [one_mul] using hg.apply hu

theorem const_apply {g : ι → E → F →L[ℝ] G} (hg : JetBound n x v g) (y : F) :
    JetBound n x v (fun i z => g i z y) :=
  hg.post (ContinuousLinearMap.apply ℝ G y)

theorem scale {g : ι → E → G} (L : F →L[ℝ] G →L[ℝ] H) (hu : JetBound n x w u)
    (hg : JetBound n x v g) :
    JetBound n x (fun i => w i * v i) (fun i z => L (u i z) (g i z)) :=
  (hu.post L).apply hg

theorem fixed {g : ι → E → G} (L : F →L[ℝ] G →L[ℝ] H) (hu : JetBound n x w u)
    (hg : JetBound n x (fun _ => 1) g) :
    JetBound n x w (fun i z => L (u i z) (g i z)) := by
  simpa only [mul_one] using scale L hu hg

end JetBound
end Curvature.Graph
