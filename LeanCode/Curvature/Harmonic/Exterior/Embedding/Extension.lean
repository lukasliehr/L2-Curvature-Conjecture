import Curvature.Harmonic.Exterior.Decay.Cutoff
import Curvature.Einstein.EuclideanNorms

/-!
# Unweighted extension in an exterior collar

Step 3 of `st:a3-harmonic-order:coordinates`. Apply the weighted
extension estimate at each order j with index j − 3/2. Then the
order-j factor is one, and all lower-order factors are at most one.
This also gives bounds for a finite sum of all the unweighted orders.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Weighted.ExteriorBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : X → E} {s : ℕ} {r R : ℝ} {D : ℝ≥0∞}

/-- Cost for a single derivative of order j, with the top weight equal to one. -/
def topCost (r R : ℝ) (j : ℕ) : ℝ≥0∞ :=
  cost (cutoff r R) (j - 3/2) j * jetCount j

def extensionCost (r R : ℝ) (s : ℕ) : ℝ≥0∞ :=
  jetCount s * ∑ a : JetIndex s, topCost r R (degree a.val)

theorem extensionCost_finite (hr : 0 < r) (hR : r < R) (s : ℕ) :
    extensionCost r R s < ⊤ :=
  ENNReal.mul_lt_top (jetCount_lt_top s) (ENNReal.sum_lt_top.mpr fun _ _ =>
    ENNReal.mul_lt_top (finite_cost (cutoff_spec hr hR) _ _) (jetCount_lt_top _))

def extend (r R : ℝ) (f : X → E) : X → E :=
  (exterior r : Set X).indicator (fun x => cutoff r R x • f x)

omit [CompleteSpace E] in
theorem extend_eq (hr : 0 < r) (hR : r < R) (f : X → E) :
    EqOn (extend r R f) f (exterior R) := by
  intro x hx
  have he := (cutoff_spec hr hR).2.2.2 x hx
  rw [extend,indicator_of_mem (exterior_anti hR.le hx),he,one_smul]

omit [CompleteSpace E] in
private theorem weighted_at_top
    (hb : ∀ a : JetIndex s, eLpNorm (derivative (exterior r) a.val f) 2
      (vol (exterior r)) ≤ D) :
    weightedNorm (exterior r) s (s - 3/2) f ≤ jetCount s * D := by
  apply weightedNorm_le_of_partials
  intro a
  refine le_trans (eLpNorm_mono fun x => ?_) (hb a)
  have he : exponent (s - 3/2) a.val ≤ 0 := by
    have h : (degree a.val : ℝ) ≤ s := by exact_mod_cast mem_indices.mp a.property
    unfold exponent
    linarith
  rw [weightedPartial,norm_smul,Real.norm_of_nonneg (factor_pos _ _ _).le]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.rpow_le_one_of_one_le_of_nonpos (weight_ge_one x) he)

private theorem partial_extend (hr : 0 < r) (hR : r < R)
    (hf : LocalSobolev (exterior r) s f) (hD : D < ⊤)
    (hb : ∀ a : JetIndex s, eLpNorm (derivative (exterior r) a.val f) 2
      (vol (exterior r)) ≤ D) (a : JetIndex s) :
    eLpNorm (derivative ⊤ a.val (extend r R f)) 2 (vol ⊤) ≤
      topCost r R (degree a.val) * D := by
  let j := degree a.val
  let δ : ℝ := j - 3/2
  have hj : j ≤ s := mem_indices.mp a.property
  have hl : weightedNorm (exterior r) j δ f ≤ jetCount j * D :=
    weighted_at_top (fun b => hb ⟨b.val,mem_indices.mpr ((mem_indices.mp b.property).trans hj)⟩)
  have hm : MemWeighted (exterior r) j δ f :=
    ⟨hf.of_le hj,hl.trans_lt (ENNReal.mul_lt_top (jetCount_lt_top _) hD)⟩
  have hη := cutoff_spec hr hR
  let g := fun x => cutoff r R x • f x
  have hg : LocalSobolev (exterior r) j g := hm.1.mul_smooth hη.1.contDiffOn
  have hz : g =ᵐ[vol (collar r ((r+R)/2))] 0 := by
    filter_upwards [ae_restrict_mem (collar r ((r+R)/2)).isOpen.measurableSet] with x hx
    exact (congrArg (· • f x) (hη.2.2.1 x (le_of_lt hx.2))).trans (zero_smul _ _)
  have he : weightedPartial ⊤ δ a.val (extend r R f) = derivative ⊤ a.val (extend r R f) := by
    have hδ : exponent δ a.val = 0 := by unfold exponent δ j; ring
    funext x
    simp [weightedPartial,factor,hδ]
  rw [← he,topCost,mul_assoc]
  refine (partial_le_weightedNorm _ _ _ (le_refl (degree a.val))).trans ?_
  rw [show weightedNorm ⊤ j δ (extend r R f) = weightedNorm (exterior r) j δ g
    from zero_extension hg hr (by linarith : r < (r+R)/2) hz δ]
  exact (weighted_bound hm hη).trans (mul_le_mul_right hl _)

theorem extension_bound (hr : 0 < r) (hR : r < R) (hf : LocalSobolev (exterior r) s f)
    (hD : D < ⊤) (hb : ∀ a : JetIndex s,
      eLpNorm (derivative (exterior r) a.val f) 2 (vol (exterior r)) ≤ D) :
    MemSobolev ⊤ s (extend r R f) ∧
      unweightedNorm ⊤ s (extend r R f) ≤ extensionCost r R s * D := by
  have hb' : unweightedNorm ⊤ s (extend r R f) ≤ extensionCost r R s * D := by
    rw [extensionCost,mul_assoc]
    refine unweightedNorm_le_of_partials fun a =>
      (partial_extend hr hR hf hD hb a).trans (mul_le_mul_left ?_ _)
    exact Finset.single_le_sum_of_canonicallyOrdered (f := fun b : JetIndex s =>
      topCost r R (degree b.val)) (Finset.mem_univ a)
  refine ⟨⟨?_,hb'.trans_lt (ENNReal.mul_lt_top (extensionCost_finite hr hR s) hD)⟩,hb'⟩
  have hη := cutoff_spec hr hR
  apply (hf.mul_smooth hη.1.contDiffOn).extend_zero hr (by linarith : r < (r+R)/2)
  filter_upwards [ae_restrict_mem (collar r ((r+R)/2)).isOpen.measurableSet] with x hx
  exact (congrArg (· • f x) (hη.2.2.1 x (le_of_lt hx.2))).trans (zero_smul _ _)

end Curvature.Weighted.ExteriorBound
