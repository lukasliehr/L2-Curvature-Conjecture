import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Square integrals on disjoint pieces and time maxima

Lemma `st:fd152-3:integration` and Lemma `st:fm152-1:time-supremum`. A function which is bounded
by constants on countably many disjoint sets has a square integral bounded by the corresponding
sum. The maximum over a compact interval of a jointly measurable function with continuous time
paths is measurable, and a supremum of functions keeps a common modulus of continuity.
-/

open Set MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.Pieces

section Integration

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [Countable ι] {E : ι → Set X}
    {H : X → ℝ} {c : ι → ℝ}

/-- The square integral on any subfamily of the pieces, in the extended nonnegative reals. -/
theorem lintegral_sq_le (hE : ∀ i, MeasurableSet (E i)) (hd : Pairwise (Function.onFun Disjoint E))
    (h₀ : ∀ x, 0 ≤ H x) (hc : ∀ i, ∀ x ∈ E i, H x ≤ c i) (S : Set ι) :
    ∫⁻ x in ⋃ i ∈ S, E i, ENNReal.ofReal (H x ^ 2) ∂μ ≤
      ∑' i : S, ENNReal.ofReal (c i ^ 2) * μ (E i) := by
  rw [biUnion_eq_iUnion,lintegral_iUnion (fun i : S => hE i)
    fun i k hik => hd fun h => hik (Subtype.ext h)]
  refine ENNReal.tsum_le_tsum fun i => ?_
  refine (setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (h₀ x) (hc i x hx) 2)).trans_eq ?_
  rw [setLIntegral_const]

/-- If the bound is finite, the function is square integrable on the union and the square of its
real norm obeys the same bound. -/
theorem norm_sq_le (hH : Measurable H) (hE : ∀ i, MeasurableSet (E i))
    (hd : Pairwise (Function.onFun Disjoint E)) (h₀ : ∀ x, 0 ≤ H x)
    (hc : ∀ i, ∀ x ∈ E i, H x ≤ c i) (S : Set ι)
    (hf : ∑' i : S, ENNReal.ofReal (c i ^ 2) * μ (E i) ≠ ∞) :
    MemLp H 2 (μ.restrict (⋃ i ∈ S, E i)) ∧
      (eLpNorm H 2 (μ.restrict (⋃ i ∈ S, E i))).toReal ^ 2 ≤
        (∑' i : S, ENNReal.ofReal (c i ^ 2) * μ (E i)).toReal := by
  have h : eLpNorm H 2 (μ.restrict (⋃ i ∈ S, E i)) ^ 2 ≤
      ∑' i : S, ENNReal.ofReal (c i ^ 2) * μ (E i) := by
    refine Eq.trans_le ?_ (lintegral_sq_le hE hd h₀ hc S)
    have hs := eLpNorm_nnreal_pow_eq_lintegral (μ := μ.restrict (⋃ i ∈ S, E i)) (f := H)
      (p := 2) two_ne_zero
    simp only [NNReal.coe_ofNat,ENNReal.coe_ofNat,ENNReal.rpow_ofNat] at hs
    rw [hs]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm,Real.norm_of_nonneg (h₀ x),ENNReal.ofReal_pow (h₀ x)]
  have ht : eLpNorm H 2 (μ.restrict (⋃ i ∈ S, E i)) < ∞ :=
    lt_top_iff_ne_top.mpr fun hn => hf (top_unique (by simpa [hn] using h))
  refine ⟨⟨hH.aestronglyMeasurable,ht⟩,?_⟩
  rw [← ENNReal.toReal_pow]
  exact ENNReal.toReal_mono hf h

end Integration

section Supremum

variable {a b : ℝ} {Y : Type*} [MeasurableSpace Y]

/-- The maximum over a compact time interval is measurable, and it is attained. -/
theorem measurable_max (hab : a ≤ b) {f : Icc a b × Y → ℝ} (hf : Measurable f)
    (hc : ∀ y, Continuous fun t => f (t,y)) :
    Measurable (fun y => ⨆ t, f (t,y)) ∧
      ∀ y, ∃ t, f (t,y) = ⨆ t, f (t,y) ∧ ∀ r, f (r,y) ≤ f (t,y) := by
  haveI : Nonempty (Icc a b) := ⟨⟨a,left_mem_Icc.mpr hab⟩⟩
  have hb (y : Y) : BddAbove (range fun t => f (t,y)) := (isCompact_range (hc y)).bddAbove
  have he : (fun y => ⨆ t, f (t,y)) = fun y => ⨆ k : ℕ, f (TopologicalSpace.denseSeq _ k,y) := by
    funext y
    have h := (TopologicalSpace.denseRange_denseSeq (Icc a b)).ciSup (hc y) (hb y)
    rw [← h]
    exact (iSup_range' (fun t => f (t,y)) (TopologicalSpace.denseSeq (Icc a b)))
  refine ⟨?_,fun y => ?_⟩
  · rw [he]
    exact Measurable.iSup fun k => hf.comp measurable_prodMk_left
  · obtain ⟨t,-,ht⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hc y).continuousOn
    have h (r) : f (r,y) ≤ f (t,y) := ht (mem_univ r)
    exact ⟨t,le_antisymm (le_ciSup (hb y) t) (ciSup_le h),h⟩

/-- A common modulus of continuity passes to the supremum, with the value zero for an empty
family. -/
theorem sup_modulus {Z I : Type*} {f : Z → I → ℝ} (hb : ∀ t, BddAbove (range fun z => f z t))
    {ρ : I → I → ℝ} (hρ : ∀ t s, 0 ≤ ρ t s) (h : ∀ z t s, |f z t - f z s| ≤ ρ t s) (t s : I) :
    |(⨆ z, f z t) - ⨆ z, f z s| ≤ ρ t s := by
  rcases isEmpty_or_nonempty Z with hZ | hZ
  · rw [Real.iSup_of_isEmpty,Real.iSup_of_isEmpty,sub_self,abs_zero]
    exact hρ t s
  · refine abs_le.mpr ⟨?_,?_⟩
    · have h' : ⨆ z, f z s ≤ (⨆ z, f z t) + ρ t s := ciSup_le fun z =>
        (by linarith [(abs_le.mp (h z t s)).1] : f z s ≤ f z t + ρ t s).trans
          (add_le_add_left (le_ciSup (hb t) z) _)
      linarith
    · have h' : ⨆ z, f z t ≤ (⨆ z, f z s) + ρ t s := ciSup_le fun z =>
        (by linarith [(abs_le.mp (h z t s)).2] : f z t ≤ f z s + ρ t s).trans
          (add_le_add_left (le_ciSup (hb s) z) _)
      linarith

/-- The statement for a modulus of the distance of two times. -/
theorem sup_time_modulus {Z : Type*} {I : Set ℝ} {f : Z → I → ℝ}
    (hb : ∀ t, BddAbove (range fun z => f z t)) {ρ : ℝ → ℝ} (hρ : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (h : ∀ z t s, |f z t - f z s| ≤ ρ |t.val - s.val|) (t s : I) :
    |(⨆ z, f z t) - ⨆ z, f z s| ≤ ρ |t.val - s.val| :=
  sup_modulus hb (ρ := fun t s => ρ |t.val - s.val|) (fun _ _ => hρ _ (abs_nonneg _)) h t s

end Supremum

end Curvature.Pieces
