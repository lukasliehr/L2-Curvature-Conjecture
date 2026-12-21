import Curvature.Calculus.Products
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Uniform estimates for a family of finite jets

For Lemma 28.22, an index represents a label, a data member and a
permitted time and slope. The weight depends on the index but is
held fixed in differentiation. The bounds include all derivatives
up to a fixed order. They are local at each centre of the family.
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


structure JetBound (n : ℕ) (x : ι → E) (w : ι → ℝ) (u : ι → E → F) : Prop where
  smooth : ∀ i, ContDiffAt ℝ ∞ (u i) (x i)
  nonneg : ∀ i, 0 ≤ w i
  estimate : ∀ k ≤ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖iteratedFDeriv ℝ k (u i) (x i)‖ ≤ C * w i

namespace JetBound
variable {n m : ℕ} {x : ι → E} {w v : ι → ℝ} {u u' : ι → E → F}
    {f : ι → F → G}

theorem finite (k : ℕ) : (k : ℕ∞ω) ≤ ∞ :=
  ENat.natCast_le_of_coe_top_le_withTop le_rfl _

theorem uniform (hu : JetBound n x w u) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (u i) (x i)‖ ≤ C * w i := by
  choose D hd h using fun j : Fin (n+1) => hu.estimate j.val (Nat.le_of_lt_succ j.isLt)
  refine ⟨1 + ∑ j, D j,le_add_of_nonneg_right (sum_nonneg fun j _ => hd j),?_⟩
  intro i k hk
  let j : Fin (n+1) := ⟨k,Nat.lt_succ_of_le hk⟩
  have he := single_le_sum (f := D) (fun j _ => hd j) (mem_univ j)
  exact (h j i).trans (mul_le_mul_of_nonneg_right
    (he.trans (le_add_of_nonneg_left zero_le_one)) (hu.nonneg i))

theorem lower (hu : JetBound n x w u) (hm : m ≤ n) : JetBound m x w u :=
  ⟨hu.smooth,hu.nonneg,fun k hk => hu.estimate k (hk.trans hm)⟩

theorem of_zero (hs : ∀ i, ContDiffAt ℝ ∞ (u i) (x i)) (hw : ∀ i, 0 ≤ w i)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ i, ‖u i (x i)‖ ≤ C * w i) :
    JetBound 0 x w u := by
  refine ⟨hs,hw,fun k hk => ⟨C,hc,fun i => ?_⟩⟩
  rw [Nat.eq_zero_of_le_zero hk,norm_iteratedFDeriv_zero]
  exact h i

theorem change_weight (hu : JetBound n x w u) (hv : ∀ i, 0 ≤ v i)
    {D : ℝ} (hd : 0 ≤ D) (h : ∀ i, w i ≤ D * v i) : JetBound n x v u := by
  refine ⟨hu.smooth,hv,fun k hk => ?_⟩
  obtain ⟨C,hc,hb⟩ := hu.estimate k hk
  refine ⟨C*D,mul_nonneg hc hd,fun i => (hb i).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i) hc

theorem mono (hu : JetBound n x w u) (h : ∀ i, w i ≤ v i) : JetBound n x v u :=
  hu.change_weight (fun i => (hu.nonneg i).trans (h i)) zero_le_one
    (fun i => (h i).trans_eq (one_mul _).symm)

theorem congr (hu : JetBound n x w u) (h : ∀ i, u i =ᶠ[𝓝 (x i)] u' i) :
    JetBound n x w u' := by
  refine ⟨fun i => (hu.smooth i).congr_of_eventuallyEq (h i).symm,hu.nonneg,fun k hk => ?_⟩
  obtain ⟨C,hc,hb⟩ := hu.estimate k hk
  exact ⟨C,hc,fun i => by rw [← ((h i).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]; exact hb i⟩

theorem succ (h₀ : JetBound 0 x w u)
    (hd : JetBound n x w (fun i => fderiv ℝ (u i))) : JetBound (n+1) x w u := by
  refine ⟨h₀.smooth,h₀.nonneg,fun k hk => ?_⟩
  cases k with
  | zero => exact h₀.estimate 0 le_rfl
  | succ k =>
    obtain ⟨C,hc,hb⟩ := hd.estimate k (Nat.le_of_succ_le_succ hk)
    exact ⟨C,hc,fun i => by rw [← norm_iteratedFDeriv_fderiv]; exact hb i⟩

theorem derivative (hu : JetBound (n+1) x w u) :
    JetBound n x w (fun i => fderiv ℝ (u i)) := by
  refine ⟨fun i => (hu.smooth i).fderiv_right (by simp),hu.nonneg,fun k hk => ?_⟩
  obtain ⟨C,hc,hb⟩ := hu.estimate (k+1) (Nat.succ_le_succ hk)
  exact ⟨C,hc,fun i => by rw [norm_iteratedFDeriv_fderiv]; exact hb i⟩

theorem add (hu : JetBound n x w u) (hv : JetBound n x w u') :
    JetBound n x w (fun i y => u i y + u' i y) := by
  refine ⟨fun i => (hu.smooth i).add (hv.smooth i),hu.nonneg,fun k hk => ?_⟩
  obtain ⟨C,hc,hb⟩ := hu.estimate k hk
  obtain ⟨D,hd,he⟩ := hv.estimate k hk
  refine ⟨C+D,add_nonneg hc hd,fun i => ?_⟩
  change ‖iteratedFDeriv ℝ k (u i + u' i) (x i)‖ ≤ _
  rw [iteratedFDeriv_add_apply ((hu.smooth i).of_le (finite k))
    ((hv.smooth i).of_le (finite k)),add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hb i) (he i))

theorem post (hu : JetBound n x w u) (L : F →L[ℝ] G) :
    JetBound n x w (fun i y => L (u i y)) := by
  refine ⟨fun i => L.contDiff.contDiffAt.comp _ (hu.smooth i),hu.nonneg,fun k hk => ?_⟩
  obtain ⟨C,hc,hb⟩ := hu.estimate k hk
  refine ⟨‖L‖*C,by positivity,fun i => ?_⟩
  rw [mul_assoc]
  exact (L.norm_iteratedFDeriv_comp_left (hu.smooth i) (finite k)).trans
    (mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _))

theorem prod {g : ι → E → G} (hu : JetBound n x w u) (hg : JetBound n x w g) :
    JetBound n x w (fun i y => (u i y,g i y)) := by
  refine ((hu.post (ContinuousLinearMap.inl ℝ F G)).add
    (hg.post (ContinuousLinearMap.inr ℝ F G))).congr fun i => ?_
  exact .of_forall fun y => by simp

theorem compact (x : ι → E) {F₀ : E → F} {O K : Set E}
    (ho : IsOpen O) (hc : IsCompact K) (hk : K ⊆ O)
    (hf : ContDiffOn ℝ ∞ F₀ O) (hx : ∀ i, x i ∈ K) (n : ℕ) :
    JetBound n x (fun _ => 1) (fun _ => F₀) := by
  refine ⟨fun i => hf.contDiffAt (ho.mem_nhds (hk (hx i))),fun _ => zero_le_one,fun k _ => ?_⟩
  have hv := hf.continuousOn_iteratedFDerivWithin (finite k) ho.uniqueDiffOn
  obtain ⟨D,hd⟩ := hc.exists_bound_of_continuousOn (hv.mono hk)
  refine ⟨max D 0,le_max_right _ _,fun i => ?_⟩
  rw [mul_one,← iteratedFDerivWithin_of_isOpen _ ho (hk (hx i))]
  exact (hd _ (hx i)).trans (le_max_left _ _)

end JetBound
end Curvature.Graph
