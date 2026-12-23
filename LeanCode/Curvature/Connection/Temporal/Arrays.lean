import Curvature.Connection.Temporal.Products
import Curvature.Initial.PhysicalTransfer.Gradient

/-!
# Finite arrays and Sobolev paths

Lemma `st:fd040-2:array-paths`. The length of an array lies between each entry and the sum of the
entries. A path in `H²` is bounded in `L²` and, through the continuous representative, in `L^∞`.
The remaining exponents follow by interpolation, with the larger of the two constants. The bounds
are applied to the slices and to their differences.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Connection.Temporal

open Weighted (X JetIndex unweightedNorm)
open Coulomb.Window (LpPath lpPath_iff)
open Elliptic.ReferenceChart (Mem)
open Sobolev (Gradient classicalGradient)

section Arrays

variable {α ι E : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype ι] [NormedAddCommGroup E]
    {p : ℝ≥0∞}

/-- The pointwise comparison of an array with its entries. -/
theorem array_entries (W : PiLp 2 fun _ : ι => E) :
    (∀ j, ‖W j‖ ≤ ‖W‖) ∧ ‖W‖ ≤ ∑ k, ‖W k‖ := by
  refine ⟨fun j => PiLp.norm_apply_le W j,?_⟩
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _

/-- **Lemma `st:fd040-2:array-paths`, component norms.** Both bounds hold for the extended norms,
hence whenever the array or its components are in `Lᵖ`. -/
theorem array_norms [MeasurableSpace E] [OpensMeasurableSpace E] {V : α → PiLp 2 fun _ : ι => E}
    (hp : 1 ≤ p) (hV : ∀ j, Measurable fun x => V x j) :
    (∀ j, eLpNorm (fun x => V x j) p μ ≤ eLpNorm V p μ) ∧
      eLpNorm V p μ ≤ ∑ k, eLpNorm (fun x => V x k) p μ := by
  refine ⟨fun j => eLpNorm_mono fun x => (array_entries (V x)).1 j,?_⟩
  have h₁ : eLpNorm V p μ ≤ eLpNorm (∑ k, fun x => ‖V x k‖) p μ := by
    refine eLpNorm_mono_real fun x => ?_
    rw [Finset.sum_apply]
    exact (array_entries (V x)).2
  refine h₁.trans ((eLpNorm_sum_le (fun k _ => (hV k).norm.aestronglyMeasurable) hp).trans_eq ?_)
  exact Finset.sum_congr rfl fun k _ => eLpNorm_norm _

/-- **Lemma `st:fd040-2:array-paths`, paths.** Componentwise continuity in `Lᵖ` is continuity of
the array. -/
theorem array_path [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {I : Set ℝ}
    {V : ℝ → α → PiLp 2 fun _ : ι => E} (hp : 1 ≤ p) :
    LpPath I p μ V ↔ ∀ j, LpPath I p μ fun t x => V t x j := by
  have hc (j : ι) : Continuous fun W : PiLp 2 (fun _ : ι => E) => W j := PiLp.continuous_apply 2 _ j
  constructor
  · intro h j
    have hb (u : α → PiLp 2 fun _ : ι => E) : eLpNorm (fun x => u x j) p μ ≤ eLpNorm u p μ :=
      eLpNorm_mono fun x => (array_entries (u x)).1 j
    exact ⟨fun t ht => (hc j).measurable.comp (h.borel t ht),
      fun t ht => (hb _).trans_lt (h.finite t ht),fun t ht =>
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.continuous t ht)
          (fun _ => zero_le) fun s => hb (V s - V t)⟩
  · intro h
    refine ⟨fun t ht => ?_,fun t ht => ?_,fun t ht => ?_⟩
    · exact (PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.mpr fun j => (h j).borel t ht)
    · exact (array_norms hp fun j => (h j).borel t ht).2.trans_lt
        (ENNReal.sum_lt_top.mpr fun j _ => (h j).finite t ht)
    have hs := tendsto_finsetSum Finset.univ fun j _ => (h j).continuous t ht
    rw [Finset.sum_const_zero] at hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs'
    exact (array_norms (V := V s - V t) hp fun j =>
      ((h j).borel s hs').sub ((h j).borel t ht)).2

end Arrays

section Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The constant `H = max(1, 4 c_{3,2})`. -/
def sobolevCost : ℝ := max 1 supBound

theorem one_le_sobolevCost : 1 ≤ sobolevCost := le_max_left _ _

omit [FiniteDimensional ℝ E] in
/-- The zeroth derivative occurs in the norm of `Hᵐ`. -/
theorem value_le_sobolev {m : ℕ} (v : X → E) : eLpNorm v 2 volume ≤ unweightedNorm ⊤ m v := by
  apply Weighted.le_of_sq_eNorm
  rw [Weighted.unweightedNorm_sq,Weighted.unweightedSq,Weighted.vol_top]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum
    (f := fun β : JetIndex m => eLpNorm (Weighted.derivative ⊤ β.val v) 2 volume ^ 2)
    (fun _ _ => zero_le) (Finset.mem_univ (Weighted.zeroIndex m)))
  rw [Weighted.zeroIndex_val,Weighted.derivative_zero]

theorem sup_le_sobolev {v : X → E} (hv : Mem 2 v) :
    eLpNorm v ⊤ volume ≤ ENNReal.ofReal supBound * unweightedNorm ⊤ 2 v := by
  obtain ⟨w,_,he,hb⟩ := h2_representative hv
  have hf : unweightedNorm ⊤ 2 v ≠ ⊤ := (Elliptic.ReferenceChart.mem_iff.mp hv).2.ne
  rw [← eLpNorm_congr_ae he,eLpNorm_exponent_top]
  refine (eLpNormEssSup_le_of_ae_bound (.of_forall hb)).trans_eq ?_
  rw [ENNReal.ofReal_mul supBound_nonneg,ENNReal.ofReal_toReal hf]

/-- The bound `‖v‖_r ≤ H ‖v‖_{H²}` for a class in `H²` at every exponent `2 ≤ r ≤ ∞`. -/
theorem norm_le_sobolev {v : X → E} (hv : Mem 2 v) {r : ℝ≥0∞} (hr : 2 ≤ r) :
    eLpNorm v r volume ≤ ENNReal.ofReal sobolevCost * unweightedNorm ⊤ 2 v := by
  have h₂ : eLpNorm v 2 volume ≤ ENNReal.ofReal sobolevCost * unweightedNorm ⊤ 2 v := by
    refine (value_le_sobolev v).trans (le_mul_of_one_le_left' ?_)
    exact ENNReal.one_le_ofReal.mpr one_le_sobolevCost
  have h₀ : eLpNorm v ⊤ volume ≤ ENNReal.ofReal sobolevCost * unweightedNorm ⊤ 2 v :=
    (sup_le_sobolev hv).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)
  rcases eq_or_ne r ⊤ with rfl | hr'
  · exact h₀
  have h₁ : 2 ≤ r.toReal := by simpa using ENNReal.toReal_mono hr' hr
  have hw := top_weights h₁
  rw [ENNReal.ofReal_toReal hr'] at hw
  have hm : AEStronglyMeasurable v volume := by
    obtain ⟨u,hu⟩ := hv.exists_class
    exact (Lp.aestronglyMeasurable _).congr hu
  have hb := Sequence.interpolation (μ := volume) (f := hm.mk v)
    hm.stronglyMeasurable_mk.norm.measurable hw.1 hw.2
  rw [← eLpNorm_congr_ae hm.ae_eq_mk,← eLpNorm_congr_ae hm.ae_eq_mk,
    ← eLpNorm_congr_ae hm.ae_eq_mk] at hb
  refine hb.trans ((mul_le_mul' (ENNReal.rpow_le_rpow h₂ (sub_nonneg.mpr hw.1.2))
    (ENNReal.rpow_le_rpow h₀ hw.1.1)).trans_eq ?_)
  rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hw.1.2) hw.1.1,sub_add_cancel,
    ENNReal.rpow_one]

theorem mem_sub {m : ℕ} {v w : X → E} (hv : Mem m v) (hw : Mem m w) : Mem m (v - w) := by
  obtain ⟨x,hx⟩ := hv.exists_class
  obtain ⟨y,hy⟩ := hw.exists_class
  exact Elliptic.ReferenceChart.mem_iff_class.mpr ⟨x - y,value_sub hx hy⟩

variable [MeasurableSpace E] [BorelSpace E] {I : Set ℝ} {V : ℝ → X → E}

omit [BorelSpace E] in
/-- **Lemma `st:fd040-2:array-paths`, embedding.** A path in `H²` with Borel slices is a path in
`Lʳ` for `2 ≤ r ≤ ∞`, with `‖V‖_r ≤ H ‖V‖_{H²}`. -/
theorem h2_path (hm : ∀ t ∈ I, Measurable (V t)) (h : HPath I 2 V) {r : ℝ≥0∞} (hr : 2 ≤ r) :
    LpPath I r volume V ∧ ∀ t ∈ I,
      eLpNorm (V t) r volume ≤ ENNReal.ofReal sobolevCost * unweightedNorm ⊤ 2 (V t) := by
  refine ⟨⟨hm,fun t ht => (norm_le_sobolev (h.mem t ht) hr).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Elliptic.ReferenceChart.mem_iff.mp (h.mem t ht)).2),
    fun t ht => ?_⟩,fun t ht => norm_le_sobolev (h.mem t ht) hr⟩
  have hc := ENNReal.Tendsto.const_mul (h.continuous t ht)
    (Or.inr (ENNReal.ofReal_ne_top (r := sobolevCost)))
  rw [mul_zero] at hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact norm_le_sobolev (mem_sub (h.mem s hs) (h.mem t ht)) hr

/-- **Lemma `st:fd040-2:array-paths`, gradients.** For smooth slices the classical gradient is a
path in `L²`, with `‖DV‖₂ ≤ ‖V‖_{H²}`. -/
theorem h2_gradient (hs : ∀ t ∈ I, ContDiff ℝ ∞ (V t)) (h : HPath I 2 V) :
    LpPath I 2 volume (fun t => classicalGradient (V t)) ∧ ∀ t ∈ I,
      eLpNorm (classicalGradient (V t)) 2 volume ≤ unweightedNorm ⊤ 2 (V t) := by
  have hb {v : X → E} (hv : ContDiff ℝ ∞ v) := Initial.PhysicalTransfer.unweighted_first hv
  have hc {v : X → E} (hv : ContDiff ℝ ∞ v) : Continuous (classicalGradient v) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      (hv.continuous_fderiv (by simp)).clm_apply continuous_const)
  refine ⟨⟨fun t ht => (hc (hs t ht)).measurable,fun t ht => (hb (hs t ht)).trans_lt
    (Elliptic.ReferenceChart.mem_iff.mp (h.mem t ht)).2,fun t ht => ?_⟩,fun t ht => hb (hs t ht)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h.continuous t ht)
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs'
  rw [← Sobolev.classicalGradient_sub (hs s hs') (hs t ht)]
  exact hb ((hs s hs').sub (hs t ht))

end Sobolev

end Curvature.Connection.Temporal
