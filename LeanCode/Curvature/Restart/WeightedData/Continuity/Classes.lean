import Curvature.Restart.WeightedData.Continuity.Difference
import Curvature.Weighted.Classes

/-!
# Continuity of the weighted Sobolev classes

Use the actual Hilbert classes for the two fields. Their distances
are computed with smooth representatives on the open exterior, so
there are no derivatives across the inner sphere.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior

open Weighted (MemWeighted)

structure Path (J : Set ℝ) (r : ℝ) (g k : ℝ → X → Mat) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  metric : ∀ t ∈ J, MemWeighted (exterior r) 2 (-1/2) (fun x => g t x - I)
  second : ∀ t ∈ J, MemWeighted (exterior r) 1 (-3/2) (k t)
  continuous : Continuous (fun t : J =>
    ((metric t.val t.property).toHs ℝ,(second t.val t.property).toHs ℝ))
  bound : ∀ t ∈ J, weightedNorm (exterior r) 2 (-1/2) (fun x => g t x - I) +
    weightedNorm (exterior r) 1 (-3/2) (k t) ≤ ENNReal.ofReal C

namespace Continuity
open Weighted (Hs zeroIndex)

variable {r R C : ℝ} {m : ℕ} {δ : ℝ} {J : Set ℝ}
    {f v : X → Mat} {g k : ℝ → X → Mat}

private theorem repr_diff (hf : MemWeighted (exterior r) m δ f)
    (hv : MemWeighted (exterior r) m δ v) :
    Hs.repr (hf.toHs ℝ - hv.toHs ℝ) =ᵐ[vol (exterior r)] f - v := by
  let a := hf.toHs ℝ
  let b := hv.toHs ℝ
  refine EventuallyEq.trans ?_ ((hf.repr_toHs ℝ).sub (hv.repr_toHs ℝ))
  filter_upwards [Lp.coeFn_sub (a.val (zeroIndex m)) (b.val (zeroIndex m))] with x hx
  change _ • (a.val (zeroIndex m) - b.val (zeroIndex m)) x = _
  rw [hx,Pi.sub_apply,smul_sub]
  rfl

theorem dist_sq (hf : MemWeighted (exterior r) m δ f)
    (hv : MemWeighted (exterior r) m δ v) :
    ENNReal.ofReal (dist (hf.toHs ℝ) (hv.toHs ℝ) ^ 2) =
      weightedNorm (exterior r) m δ (f - v) ^ 2 := by
  rw [dist_eq_norm,Hs.norm_sq,← Weighted.weightedNorm_sq,
    (Hs.localSobolev _).norm_congr (repr_diff hf hv)]

private theorem class_continuous {F : ℝ → X → Mat}
    (hF : ∀ t ∈ J, MemWeighted (exterior r) m δ (F t))
    (h : ∀ s ∈ J, Tendsto (fun t => weightedNorm (exterior r) m δ (F t - F s) ^ 2)
      (𝓝[J] s) (𝓝 0)) :
    Continuous (fun t : J => (hF t.val t.property).toHs ℝ) := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun t : J =>
      ENNReal.ofReal (dist ((hF t.val t.property).toHs ℝ) ((hF s.val s.property).toHs ℝ) ^ 2))
      (𝓝 s) (𝓝 0) := by
    simp_rw [dist_sq]
    exact (tendsto_nhdsWithin_iff_subtype s.property _ _).mp (h s.val s.property)
  have hh := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht).sqrt
  simpa only [Function.comp_def,ENNReal.toReal_ofReal (sq_nonneg _),
    Real.sqrt_sq dist_nonneg,ENNReal.toReal_zero,Real.sqrt_zero] using hh

private theorem component_bound {a : ℝ≥0∞} (hC : 0 ≤ C) (h : a ^ 2 ≤ 4 * ENNReal.ofReal C) :
    a ≤ ENNReal.ofReal (2 * Real.sqrt C) := by
  apply Weighted.le_of_sq_eNorm
  rw [← ENNReal.ofReal_pow (by positivity),mul_pow,Real.sq_sqrt hC,
    ENNReal.ofReal_mul (by positivity)]
  norm_num
  exact h

theorem classes (hg : Joint J R g) (hk : Joint J R k) (hr : R < r)
    {A B : ℝ≥0∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤) (hC : 0 ≤ C)
    (hi : ∀ t ∈ J, outer r (Wsq (g t) (k t)) ≤ ENNReal.ofReal C)
    (ht : ∀ s ∈ J, ∀ L > r, ∀ t ∈ J, outer (2*L) (Wsq (g t) (k t)) ≤
      A * outer L (Wsq (g s) (k s)) + B * ENNReal.ofReal |t-s|) :
    Path J r g k (4 * Real.sqrt C) := by
  have sub : (exterior r : Set X) ⊆ exterior R := fun _ hx => hr.trans hx
  have sg (t) (h : t ∈ J) := (slice_smooth hg h).mono sub
  have su (t) (h : t ∈ J) := deviation_smooth (sg t h)
  have sk (t) (h : t ∈ J) := (slice_smooth hk h).mono sub
  have b (t) (h : t ∈ J) :
      weightedNorm (exterior r) 2 (-1/2) (deviation (g t)) ≤ ENNReal.ofReal (2*Real.sqrt C) ∧
      weightedNorm (exterior r) 1 (-3/2) (k t) ≤ ENNReal.ofReal (2*Real.sqrt C) := by
    have hu := (square_bounds (su t h) (sk t h)).1
    have he : outer r (square (deviation (g t)) (k t)) = outer r (Wsq (g t) (k t)) :=
      outer_square_eq (sg t h) (sk t h)
    rw [he] at hu
    have hl := hu.trans (mul_le_mul_right (hi t h) _)
    exact ⟨component_bound hC (le_self_add.trans hl),component_bound hC (le_add_self.trans hl)⟩
  have mg (t) (h : t ∈ J) : MemWeighted (exterior r) 2 (-1/2) (deviation (g t)) :=
    ⟨Weighted.classical_localSobolev ((su t h).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)),(b t h).1.trans_lt ENNReal.ofReal_lt_top⟩
  have mk (t) (h : t ∈ J) : MemWeighted (exterior r) 1 (-3/2) (k t) :=
    ⟨Weighted.classical_localSobolev ((sk t h).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)),(b t h).2.trans_lt ENNReal.ofReal_lt_top⟩
  have lim (s) (hs : s ∈ J) : Tendsto (fun t =>
      weightedNorm (exterior r) 2 (-1/2) (deviation (g t) - deviation (g s)) ^ 2 +
      weightedNorm (exterior r) 1 (-3/2) (k t - k s) ^ 2) (𝓝[J] s) (𝓝 0) := by
    have hx := square_limit hg hk hs hr hA hB ((hi s hs).trans_lt ENNReal.ofReal_lt_top) (ht s hs)
    have hy := ENNReal.Tendsto.const_mul (a := 4) hx (.inr (by norm_num))
    rw [mul_zero] at hy
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hy
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with t h
    exact (square_bounds ((su t h).sub (su s hs)) ((sk t h).sub (sk s hs))).1
  refine ⟨by positivity,mg,mk,Continuous.prodMk (class_continuous mg ?_) (class_continuous mk ?_),?_⟩
  · intro s hs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (lim s hs)
      (fun _ => zero_le) (fun _ => le_self_add)
  · intro s hs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (lim s hs)
      (fun _ => zero_le) (fun _ => le_add_self)
  · intro t h
    refine (add_le_add (b t h).1 (b t h).2).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

end Continuity
end Curvature.Restart.Exterior
