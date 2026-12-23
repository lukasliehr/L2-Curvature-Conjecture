import Curvature.Analysis.DominatedNorm

/-!
# Strong measurability of a continuous array with finite slice norms

Part 7, `st:fd039-1:strong-slice`. The restrictions of the array to closed
balls are continuous paths in `L³(dx)`, since the array is uniformly
continuous on the product with a ball. They converge at every time to the
path itself, so the path is a pointwise limit of continuous paths.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Strategy.CapSpaces

local notation "X" => EuclideanSpace ℝ (Fin 3)

local instance : Fact ((1:ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

variable {W : Type*} [NormedAddCommGroup W] {a b : ℝ} {F : ℝ → X → W}

/-- The part of a slice in the closed ball of radius `R`. -/
def ballPart (F : ℝ → X → W) (R : ℕ) (t : ℝ) : X → W := (closedBall (0:X) R).indicator (F t)

theorem ballPart_mem (hm : ∀ t : Icc a b, MemLp (F t) 3 (volume : Measure X)) (R : ℕ)
    (t : Icc a b) : MemLp (ballPart F R t) 3 (volume : Measure X) :=
  (hm t).indicator isClosed_closedBall.measurableSet

/-- The restricted paths are continuous. -/
theorem ballPart_continuous (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hm : ∀ t : Icc a b, MemLp (F t) 3 (volume : Measure X)) (R : ℕ) :
    Continuous fun t : Icc a b => (ballPart_mem hm R t).toLp (ballPart F R t) := by
  let B := closedBall (0:X) R
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hu : UniformContinuousOn (Function.uncurry F) (Icc a b ×ˢ B) :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous
      (hF.mono (prod_mono_right (subset_univ _)))
  refine continuous_iff_continuousAt.mpr fun u => ?_
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).mpr ?_
  set V := volume B ^ (3:ℝ≥0∞).toReal⁻¹
  have hv : V ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_closedBall_lt_top).ne
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hle⟩ : ∃ δ : ℝ, 0 < δ ∧ V * ENNReal.ofReal δ ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl|hε'
    · exact ⟨1,one_pos,le_top⟩
    have hs : V + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hv,ENNReal.one_ne_top⟩
    have hc' : ε / (V + 1) ≠ ⊤ := (ENNReal.div_lt_top hε' (by simp)).ne
    refine ⟨_,ENNReal.toReal_pos (ENNReal.div_pos hε.ne' hs).ne' hc',?_⟩
    rw [ENNReal.ofReal_toReal hc']
    exact (mul_le_mul_left le_self_add _).trans ENNReal.mul_div_le
  obtain ⟨ρ,hρ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu δ hδ
  filter_upwards [ball_mem_nhds u hρ] with t ht
  refine le_trans ?_ hle
  have he : ballPart F R t - ballPart F R u = B.indicator (F t - F u) :=
    (indicator_sub' _ _ _).symm
  rw [he,eLpNorm_indicator_eq_eLpNorm_restrict hB]
  have hb : ∀ᵐ x ∂(volume : Measure X).restrict B, ‖(F t - F u) x‖ ≤ δ := by
    filter_upwards [ae_restrict_mem hB] with x hx
    have h := hd (t,x) ⟨t.2,hx⟩ (u,x) ⟨u.2,hx⟩ (by
      rw [Prod.dist_eq,dist_self]
      exact max_lt ht hρ)
    rw [Pi.sub_apply,← dist_eq_norm]
    exact h.le
  refine (eLpNorm_le_of_ae_bound hb).trans_eq ?_
  rw [Measure.restrict_apply_univ]

/-- Lemma `st:fd039-1:strong-slice`, with any normed space of values. The path of slices is
strongly measurable everywhere, hence Borel and strongly measurable for every measure on the
interval, and a bound of the slices bounds its `L^∞` norm. -/
theorem strong_slice (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hm : ∀ t : Icc a b, MemLp (F t) 3 (volume : Measure X)) :
    let P : Icc a b → Lp W 3 (volume : Measure X) := fun t => (hm t).toLp (F t)
    StronglyMeasurable P ∧ Measurable[_,borel _] P ∧ ∀ μ : Measure (Icc a b),
      AEStronglyMeasurable P μ ∧ ∀ L : ℝ≥0∞,
        (∀ t : Icc a b, eLpNorm (F t) 3 (volume : Measure X) ≤ L) → eLpNorm P ⊤ μ ≤ L := by
  intro P
  have hs : StronglyMeasurable P := by
    refine stronglyMeasurable_of_tendsto atTop
      (fun R : ℕ => (ballPart_continuous hF hm R).stronglyMeasurable) ?_
    refine tendsto_pi_nhds.mpr fun t => ?_
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).mpr ?_
    have h := (DominatedNorm.tails (l := atTop) (A := fun R : ℕ => (closedBall (0:X) R)ᶜ)
      (by norm_num) (by norm_num) (hm t) (fun _ => isClosed_closedBall.measurableSet.compl)
      (.of_forall fun x => (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)).mono
        fun R hR => by simpa using hR)).2.1
    refine h.congr fun R => ?_
    rw [indicator_compl,← eLpNorm_neg,neg_sub]
    rfl
  letI : MeasurableSpace (Lp W 3 (volume : Measure X)) := borel _
  haveI : BorelSpace (Lp W 3 (volume : Measure X)) := ⟨rfl⟩
  refine ⟨hs,hs.measurable,fun μ => ⟨hs.aestronglyMeasurable,fun L hL => ?_⟩⟩
  rw [eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound (.of_forall fun t => ?_)
  rw [Lp.enorm_toLp]
  exact hL t

end Curvature.Strategy.CapSpaces
