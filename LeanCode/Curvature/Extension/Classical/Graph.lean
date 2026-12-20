import Curvature.Extension.Classical.Norms
import Curvature.Weighted.Hilbert

/-!
# Reweighting the closed Sobolev graph

Definition 42.2, `st:classical-extension:coupled`. Each old multi-index
must occur. Repetitions are permitted and each occurrence contributes
to the new Hilbert norm. The two applications use one copy per
multi-index and one copy per ordered string, respectively.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

/-- Selection of derivative entries, with every required entry represented. -/
structure Layout (s : ℕ) (ι : Type) where
  idx : ι → JetIndex s
  covers : Function.Surjective idx

def multiLayout (s : ℕ) : Layout s (JetIndex s) := ⟨id, Function.surjective_id⟩

def orderedLayout (s : ℕ) : Layout s (Word s) :=
  ⟨toIndex, fun α => ⟨sortedWord α, toIndex_sortedWord α⟩⟩

abbrev Raw (E : Type*) [NormedAddCommGroup E] (ι : Type) := PiLp 2 (fun _ : ι => Slot ⊤ E)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {s : ℕ} {ν : ℝ} {ι : Type} [Fintype ι] (L : Layout s ι)

/-- The reweighted tuple in the original functions' ambient L² classes. -/
def jet (u : Hs ℝ E ⊤ s ν) : Raw E ι :=
  WithLp.toLp 2 fun i => ((mem_iff.mpr (Hs.mem u)).term_mem (L.idx i)).toLp _

omit [Fintype ι] in
theorem jet_ae (u : Hs ℝ E ⊤ s ν) (i : ι) :
    ⇑(jet L u i) =ᵐ[vol ⊤] term ⊤ ν (L.idx i).val (Hs.repr u) :=
  ((mem_iff.mpr (Hs.mem u)).term_mem (L.idx i)).coeFn_toLp

omit [Fintype ι] in
theorem jet_rescale (u : Hs ℝ E ⊤ s ν) (i : ι) :
    ⇑(jet L u i) =ᵐ[vol ⊤] fun x =>
      (multiplier ν (L.idx i).val x / factor ν (L.idx i).val x) • u.val (L.idx i) x := by
  filter_upwards [jet_ae L u i, Hs.weighted_eq u (L.idx i)] with x he h
  rw [he, ← h, term, weightedPartial, smul_smul, div_mul_cancel₀ _ (factor_pos _ _ _).ne']

def jetLinear (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ν : ℝ) : Hs ℝ E ⊤ s ν →ₗ[ℝ] Raw E ι where
  toFun := jet L
  map_add' u v := by
    refine PiLp.ext fun i => Lp.ext ?_
    filter_upwards [jet_rescale L (u + v) i, jet_rescale L u i, jet_rescale L v i,
      Lp.coeFn_add (jet L u i) (jet L v i),
      Lp.coeFn_add (u.val (L.idx i)) (v.val (L.idx i))] with x hs hu hv h₁ h₂
    change jet L (u + v) i x = (jet L u i + jet L v i) x
    rw [h₁, Pi.add_apply, hu, hv, hs]
    change _ • (u.val (L.idx i) + v.val (L.idx i)) x = _
    rw [h₂, Pi.add_apply, smul_add]
  map_smul' c u := by
    refine PiLp.ext fun i => Lp.ext ?_
    filter_upwards [jet_rescale L (c • u) i, jet_rescale L u i,
      Lp.coeFn_smul c (jet L u i), Lp.coeFn_smul c (u.val (L.idx i))] with x hs hu h₁ h₂
    change jet L (c • u) i x = (c • jet L u i) x
    rw [h₁, Pi.smul_apply, hu, hs]
    change _ • (c • u.val (L.idx i)) x = _
    rw [h₂, Pi.smul_apply, smul_comm]

def distortion (ν : ℝ) (α : Weighted.Index) := (2 : ℝ) ^ (|exponent ν α| / 2)

theorem distortion_pos (ν : ℝ) (α : Weighted.Index) : 0 < distortion ν α := by
  unfold distortion
  positivity

omit [Fintype ι] in
theorem jet_norm_bounds (u : Hs ℝ E ⊤ s ν) (i : ι) :
    ‖jet L u i‖ ≤ distortion ν (L.idx i).val * ‖u.val (L.idx i)‖ ∧
    ‖u.val (L.idx i)‖ ≤ distortion ν (L.idx i).val * ‖jet L u i‖ := by
  have ht := distortion_pos ν (L.idx i).val
  have hpoint (x : X) :
      (distortion ν (L.idx i).val)⁻¹ ≤
        multiplier ν (L.idx i).val x / factor ν (L.idx i).val x ∧
      multiplier ν (L.idx i).val x / factor ν (L.idx i).val x ≤
        distortion ν (L.idx i).val := by
    obtain ⟨hl, hu⟩ := powers_comparison x (exponent ν (L.idx i).val)
    rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hl
    exact ⟨(le_div_iff₀ (factor_pos _ _ _)).mpr hl, (div_le_iff₀ (factor_pos _ _ _)).mpr hu⟩
  have hnorm : ∀ᵐ x ∂vol ⊤, ‖jet L u i x‖ =
      multiplier ν (L.idx i).val x / factor ν (L.idx i).val x * ‖u.val (L.idx i) x‖ := by
    filter_upwards [jet_rescale L u i] with x hx
    rw [hx, norm_smul, Real.norm_of_nonneg
      (div_nonneg (multiplier_pos _ _ _).le (factor_pos _ _ _).le)]
  constructor
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hnorm] with x hx
    rw [hx]
    exact mul_le_mul_of_nonneg_right (hpoint x).2 (norm_nonneg _)
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hnorm] with x hx
    rw [hx, ← inv_mul_le_iff₀ ht]
    exact mul_le_mul_of_nonneg_right (hpoint x).1 (norm_nonneg _)

private theorem norm_le_sum {F : Type*} [NormedAddCommGroup F] (u : PiLp 2 (fun _ : ι => F))
    (c : ι → ℝ) {D : ℝ} (hd : 0 ≤ D) (h : ∀ i, ‖u i‖ ≤ c i * D) :
    ‖u‖ ≤ Real.sqrt (∑ i, (c i) ^ 2) * D := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hd)
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2

def jetMap (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ν : ℝ) : Hs ℝ E ⊤ s ν →L[ℝ] Raw E ι :=
  (jetLinear L E ν).mkContinuous (Real.sqrt (∑ i, distortion ν (L.idx i).val ^ 2))
    fun u => norm_le_sum (jet L u) (fun i => distortion ν (L.idx i).val) (norm_nonneg u)
      fun i => (jet_norm_bounds L u i).1.trans (mul_le_mul_of_nonneg_left
        (PiLp.norm_apply_le u.val _) (distortion_pos _ _).le)

def backConstant (s : ℕ) (ν : ℝ) : ℝ≥0 :=
  ⟨Real.sqrt (∑ α : JetIndex s, distortion ν α.val ^ 2), Real.sqrt_nonneg _⟩

theorem jetMap_antilipschitz (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ν : ℝ) : AntilipschitzWith (backConstant s ν) (jetMap L E ν) := by
  refine ContinuousLinearMap.antilipschitz_of_bound _ fun u =>
    norm_le_sum u.val (fun α => distortion ν α.val) (norm_nonneg (jet L u)) ?_
  intro α
  obtain ⟨i, rfl⟩ := L.covers α
  exact (jet_norm_bounds L u i).2.trans (mul_le_mul_of_nonneg_left
    (PiLp.norm_apply_le (jet L u) i) (distortion_pos _ _).le)

def jetRange (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ν : ℝ) := LinearMap.range (jetLinear L E ν)

theorem jetRange_closed (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ν : ℝ) : IsClosed (jetRange L E ν : Set (Raw E ι)) :=
  (jetMap_antilipschitz L E ν).isClosed_range (jetMap L E ν).uniformContinuous

abbrev Space (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ν : ℝ) := ↥(jetRange L E ν)

instance Space.completeSpace : CompleteSpace (Space L E ν) :=
  (jetRange_closed L E ν).isComplete.completeSpace_coe

abbrev Cartesian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (m : ℕ) (δ : ℝ) := Space (multiLayout m) E δ

abbrev Ordered (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (m : ℕ) (δ : ℝ) := Space (orderedLayout m) E δ

end Curvature.Extension.Classical
