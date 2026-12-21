import Curvature.Hilbert.LevelBound.Iteration
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Pointwise bounds from strict level sets

Lemma 6.24 (`st:scalar:level-bound`). Compare the sixth norm directly
with the norm of the constant on the strict level. This proves finiteness
of its measure before any conversion to real numbers.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Hilbert

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v : X → ℝ} {a : ℝ}

theorem sixth_level (hv : Measurable v) (hv₆ : MemLp v 6 μ) (ha : 0 < a) :
    μ {x | a < v x} < ⊤ ∧
    a * (μ.real {x | a < v x}) ^ (1/6:ℝ) ≤ (eLpNorm v 6 μ).toReal := by
  let V := {x | a < v x}
  have hm : MeasurableSet V := measurableSet_lt measurable_const hv
  have he : eLpNorm (V.indicator (fun _ => a)) 6 μ ≤ eLpNorm v 6 μ := by
    refine eLpNorm_mono fun x => ?_
    by_cases h : x ∈ V
    · rw [indicator_of_mem h,Real.norm_of_nonneg ha.le,Real.norm_eq_abs]
      exact (le_of_lt (show a < v x from h)).trans (le_abs_self _)
    rw [indicator_of_notMem h,norm_zero]
    exact norm_nonneg _
  rw [eLpNorm_indicator_const hm (by norm_num) (by simp),Real.enorm_of_nonneg ha.le,
    ENNReal.toReal_ofNat] at he
  constructor
  · have hh := he.trans_lt hv₆.eLpNorm_lt_top
    by_contra! h
    rw [show μ V = ⊤ from top_unique h,ENNReal.top_rpow_of_pos (by norm_num),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne'] at hh
    exact lt_irrefl _ hh
  · have hh := ENNReal.toReal_mono hv₆.eLpNorm_ne_top he
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal ha.le,← ENNReal.toReal_rpow] at hh
    exact hh

variable [TopologicalSpace X] [OpensMeasurableSpace X]

theorem truncation_sixth (hv : Continuous v) (hn : ∀ x, 0 ≤ v x) (hv₆ : MemLp v 6 μ) (ha : 0 < a) :
    MemLp (fun x => max (v x-a) 0) 6 μ := by
  refine hv₆.mono' ((hv.sub continuous_const).sup continuous_const).measurable.aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ ha.le) (hn x)

theorem level_bound [μ.IsOpenPosMeasure] {A D : ℝ}
    (hv : Continuous v) (hn : ∀ x, 0 ≤ v x) (hv₆ : MemLp v 6 μ)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (h₆ : (eLpNorm v 6 μ).toReal ≤ D)
    (h : ∀ t : ℝ, 0 < t → (eLpNorm (fun x => max (v x-t) 0) 6 μ).toReal ≤
      A * (μ.real {x | t < v x}) ^ (1/3:ℝ)) :
    (∀ b : ℝ, 0 < b → ∀ x, v x ≤ b + 4*A*D/b) ∧ ∀ x, v x ≤ 4 * Real.sqrt (A*D) := by
  let H (t : ℝ) := (μ.real {x | t < v x}) ^ (1/6:ℝ)
  have ht (t : ℝ) (hp : 0 < t) := sixth_level hv.measurable hv₆ hp
  have hm (t l : ℝ) (hp : 0 < t) (hl : t ≤ l) : H l ≤ H t := by
    refine Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ (by norm_num)
    exact ENNReal.toReal_mono (ht t hp).1.ne (measure_mono fun _ hx => hl.trans_lt hx)
  have hs (t l : ℝ) (hp : 0 < t) (hl : t < l) : (l-t)*H l ≤ A*(H t)^2 := by
    have hc : Continuous (fun x => max (v x-t) 0) :=
      (hv.sub continuous_const).sup continuous_const
    have he := (sixth_level hc.measurable (truncation_sixth hv hn hv₆ hp)
      (sub_pos.mpr hl)).2.trans (h t hp)
    have hset : {x | l-t < max (v x-t) 0} = {x | l < v x} := by
      ext x
      simp only [mem_setOf_eq,lt_max_iff,sub_lt_sub_iff_right,
        not_lt_of_ge (sub_nonneg.mpr hl.le),or_false]
    rw [hset] at he
    unfold H
    rw [← Real.rpow_mul_natCast measureReal_nonneg,show (1/6:ℝ) * (↑(2:ℕ) : ℝ) = 1/3 by
      norm_num]
    exact he
  have bound (b : ℝ) (hb : 0 < b) (x : X) : v x ≤ b + 4*A*D/b := by
    let l := b + 4*A*D/b
    have hi : H l ≤ 0 := LevelBound.decay hD hA hb
      (fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg _) hm
      (fun t hp => (ht t hp).2.trans h₆) hs
    by_contra! hx
    have ho : IsOpen {x | l < v x} := isOpen_lt continuous_const hv
    have hμ : 0 < μ.real {x | l < v x} := ENNReal.toReal_pos
      (ho.measure_ne_zero μ ⟨x,hx⟩) (ht l (by unfold l; positivity)).1.ne
    exact hi.not_gt (Real.rpow_pos_of_pos hμ _)
  exact ⟨bound,fun x => LevelBound.optimize hA hD fun b hb => bound b hb x⟩

end Curvature.Hilbert
