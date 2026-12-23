import Curvature.LowReference.FramedReference.Restricted

/-!
# Reference estimates on a compact product

Lemma `st:a30-framed-reference:windows`. Fix a selected product on `[0,S]`, `0 < S ≤ 1`, and
`0 < ε ≤ 1` with `C_buf d ≤ ε`. It is a reference slab in the physical normalization with
`C_I = C_buf`, it has the window regularity on every positive prefix, and its instantaneous sum at
zero is at most `C_buf d`. All quantities of the bootstrap and `D` are unchanged in the restrictions
to prefixes. The control `Y` is continuous and nondecreasing, tests the tried quantities and `D` on
every prefix, and `Y(0) ≤ 1/M`. In particular the restriction to `[0,s]` is provisional exactly if
`Y(s) ≤ 1`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.Selected

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Coulomb.TimeRecord (WindowRegularity)
open Initial.Annulus (Parameters)
open Strategy (InitialPair Phases ReferenceLabel ReferenceSlab Slab)
open Strategy.Label
open Terminal (InputChoices PreparedInput)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p}

namespace SelectedProduct

variable {N : BufferNumbers} {D : PreparedInput P} {a : ℝ} (R : SelectedProduct.{u} N D a)

/-- The control `Y(s) = max_{j ∈ J} sup_{0 ≤ r ≤ s} Φ_j(r)/b_j`, `J = J_try ∪ {D}`, of
`st:low-reference:time-window:bootstrap` for the product. -/
def control (M ε d s : ℝ) : ℝ := TimeWindow.prefixSize R.label R.spacePhases M ε d s

section

variable (ha : a ≤ 1) {ε : ℝ} (hε : ε ∈ Ioc (0:ℝ) 1) (h : N.Cbuf * D.d ≤ ε)

/-- The reference slab has the spacetime, the frame, the labels and the phases of the product. Its
initial pair is the physical one. -/
theorem reference_fields : (R.reference ha hε h).S = R.slab ∧
    (R.reference ha hε h).pair = .physical p D.input ∧
    (R.reference ha hε h).S.τ = a := ⟨rfl,rfl,rfl⟩

include ha hε h in
/-- The tested values of the control are the quantities `Φ_j(r)` and `D(r)` of the product. -/
theorem window_value {r : ℝ} (hr : r ∈ Icc 0 a) :
    (∀ j ∈ ReferenceLabel.trial, TimeWindow.windowValue R.label R.spacePhases (some j) r =
      slabValue R.spacePhases r j) ∧
    TimeWindow.windowValue R.label R.spacePhases none r = R.distortion r := by
  refine ⟨fun j hj => ?_,R.distortion_eq hr.2⟩
  rcases hr.1.eq_or_lt with rfl | h₀
  · have h₁ : slabValue R.spacePhases 0 j = TimeWindow.trialValue R.spacePhases 0 j :=
      (dif_neg fun h => h.1.false).trans (if_pos hj)
    exact h₁.symm
  · exact (TimeWindow.trialValue_eq (R.reference ha hε h) h₀ hr.2 hj).trans
      ((referenceValue_eq (R.reference ha hε h) h₀ hr.2 j).symm.trans
        (slabValue_eq R.spacePhases h₀ hr.2 j).symm)

variable {M d : ℝ} (hM : 1 ≤ M) (hd : 0 < d)

include ha hε h hM hd

/-- The control is continuous and nondecreasing on `[0,a]`, and all tested quantities are finite.
For `α ≥ 0` the inequality `Y(s) ≤ α` holds exactly if all tests hold on `[0,s]` with the factor
`α`. -/
theorem control_test : ContinuousOn (R.control M ε d) (Icc 0 a) ∧
    MonotoneOn (R.control M ε d) (Icc 0 a) ∧
    (∀ s ∈ Icc 0 a, (∀ j ∈ ReferenceLabel.trial, slabValue R.spacePhases s j < ⊤) ∧
      R.distortion s < ⊤) ∧
    ∀ s ∈ Icc 0 a, ∀ α : ℝ, 0 ≤ α → (R.control M ε d s ≤ α ↔ ∀ r ∈ Icc 0 s,
      (∀ j ∈ ReferenceLabel.trial, slabValue R.spacePhases r j ≤
        ENNReal.ofReal (α * ReferenceLabel.bound M ε j)) ∧
      R.distortion r ≤ ENNReal.ofReal (α * d)) := by
  obtain ⟨C,hC⟩ := R.comparison
  obtain ⟨h₁,h₂,h₃,h₄⟩ := TimeWindow.prefix_test (R.reference ha hε h) hM hd (R.regularity ha)
    (R.space_comparison hC)
  have hs (j : ReferenceLabel) (hj : j ∈ ReferenceLabel.trial) :
      some j ∈ TimeWindow.windowTests :=
    Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hj)
  have hn : none ∈ TimeWindow.windowTests := Finset.mem_insert_self _ _
  have hf (s : ℝ) (h : s ∈ Icc 0 a) :
      (∀ j ∈ ReferenceLabel.trial, slabValue R.spacePhases s j < ⊤) ∧ R.distortion s < ⊤ := by
    obtain ⟨k₁,k₂⟩ := R.window_value ha hε ‹_› h
    exact ⟨fun j hj => k₁ j hj ▸ (h₁ (some j) (hs j hj) s h).1,k₂ ▸ (h₁ none hn s h).1⟩
  refine ⟨h₂,h₃,hf,fun s hs' α hα => (h₄ s hs' α).trans ⟨fun H r hr => ?_,fun H j hj r hr => ?_⟩⟩
  · have hr' : r ∈ Icc 0 a := ⟨hr.1,hr.2.trans hs'.2⟩
    obtain ⟨k₁,k₂⟩ := R.window_value ha hε h hr'
    obtain ⟨f₁,f₂⟩ := hf r hr'
    constructor
    · intro j hj
      have hb : 0 ≤ ReferenceLabel.bound M ε j :=
        (ReferenceLabel.bound_pos (zero_lt_one.trans_le hM) hε.1 j).le
      refine (ENNReal.le_ofReal_iff_toReal_le (f₁ j hj).ne (mul_nonneg hα hb)).mpr ?_
      rw [← k₁ j hj]
      exact H (some j) (hs j hj) r hr
    · refine (ENNReal.le_ofReal_iff_toReal_le f₂.ne (mul_nonneg hα hd.le)).mpr ?_
      rw [← k₂]
      exact H none hn r hr
  · have hr' : r ∈ Icc 0 a := ⟨hr.1,hr.2.trans hs'.2⟩
    obtain ⟨k₁,k₂⟩ := R.window_value ha hε h hr'
    obtain ⟨H₁,H₂⟩ := H r hr
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hα
      (TimeWindow.windowBound_pos (zero_lt_one.trans_le hM) hε.1 hd j).le) ?_
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact k₂.trans_le H₂
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
      exact (k₁ i hi).trans_le (H₁ i hi)

/-- `Y(0) ≤ 1/M`: at zero only (B1), (B3) and (B4) can be nonzero, and each is at most
`C_buf d ≤ ε`. -/
theorem control_zero : R.control M ε d 0 ≤ 1 / M := by
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  refine ((R.control_test ha hε h hM hd).2.2.2 0 ⟨le_rfl,R.positive.le⟩ (1 / M)
    (by positivity)).mpr fun r hr => ?_
  obtain rfl : r = 0 := le_antisymm hr.2 hr.1
  refine ⟨fun j hj => ?_,R.distortion_zero.trans_le zero_le⟩
  obtain ⟨-,-,-,h₂,h₅,h₆,h₇,-⟩ := slabValue_zero R.spacePhases
  have hi : slabValue R.spacePhases 0 (some b1) + slabValue R.spacePhases 0 (some b3) +
      slabValue R.spacePhases 0 (some b4) ≤ ENNReal.ofReal (1 / M * (M * ε)) := by
    refine R.instantaneous.trans (ENNReal.ofReal_le_ofReal (h.trans_eq ?_))
    field_simp
  simp only [ReferenceLabel.trial,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (le_self_add.trans le_self_add).trans hi
  · exact h₂.trans_le zero_le
  · exact (le_add_self.trans le_self_add).trans hi
  · exact le_add_self.trans hi
  · exact h₅.trans_le zero_le
  · exact h₆.trans_le zero_le
  · exact h₇.trans_le zero_le

/-- The restriction to `[0,s]`, `0 < s ≤ a`, is provisional exactly if `Y(s) ≤ 1`. -/
theorem restrict_provisional {s : ℝ} (h₀ : 0 < s) (hs : s ≤ a) :
    (R.restrict h₀ hs).Provisional M ε d ↔ R.control M ε d s ≤ 1 := by
  have hs' : s ∈ Icc 0 a := ⟨h₀.le,hs⟩
  obtain ⟨-,hm,-,ht⟩ := R.control_test ha hε h hM hd
  have hsub : ReferenceLabel.trial ⊆ ReferenceLabel.all := Finset.subset_union_left
  constructor
  · intro H
    refine (ht s hs' 1 zero_le_one).mpr fun r hr => ?_
    rcases hr.1.eq_or_lt with rfl | hr₀
    · have hz : R.control M ε d 0 ≤ 1 := (R.control_zero ha hε h hM hd).trans
        ((div_le_one (zero_lt_one.trans_le hM)).mpr hM)
      exact (ht 0 ⟨le_rfl,R.positive.le⟩ 1 zero_le_one).mp hz 0 ⟨le_rfl,le_rfl⟩
    · refine ⟨fun j hj => ?_,?_⟩
      · rw [one_mul,slabValue_eq _ hr₀ (hr.2.trans hs),
          ← R.restrict_reference h₀ hs hr₀ hr.2 (hsub hj)]
        exact H.bootstrap r hr₀ hr.2 j hj
      · rw [one_mul,← R.restrict_distortion h₀ hs hr.2]
        exact H.shear r hr
  · intro H
    have H' := (ht s hs' 1 zero_le_one).mp H
    refine ⟨hs.trans ha,fun r hr₀ hr j hj => ?_,fun r hr => ?_⟩
    · have h₁ := (H' r ⟨hr₀.le,hr⟩).1 j hj
      rw [one_mul,slabValue_eq _ hr₀ (hr.trans hs)] at h₁
      exact (R.restrict_reference h₀ hs hr₀ hr (hsub hj)).trans_le h₁
    · have h₁ := (H' r hr).2
      rw [one_mul] at h₁
      exact (R.restrict_distortion h₀ hs hr.2).trans_le h₁

/-- **Lemma** `st:a30-framed-reference:windows`. A selected product on `[0,a]`, `0 < a ≤ 1`, with
`0 < ε ≤ 1` and `C_buf d ≤ ε`, is a reference slab in the physical normalization with
`C_I = C_buf`. It has the window regularity on `[0,a]` and on every positive prefix. The
instantaneous sum at zero is at most `C_buf d`. For `0 < s ≤ a` the quantities `Φ_j(r)`,
`j ∈ J_ref`, and `D(r)`, `0 ≤ r ≤ s`, are unchanged if they are evaluated in the restricted product.
For `M ≥ 1` and `d_* > 0` the control Y is continuous and nondecreasing, tests `J_try` and `D` on
every prefix, and `Y(0) ≤ 1/M`. -/
theorem framed_reference :
    (∃ Q : ReferenceSlab.{u} A N.Cbuf ε, Q = R.reference ha hε h ∧ Q.S = R.slab ∧
      Q.pair = .physical p D.input ∧ Q.S.τ = a) ∧
    (WindowRegularity R.slab R.label R.B ∧ ∀ s (h₀ : 0 < s) (hs : s ≤ a),
      WindowRegularity (R.restrict h₀ hs).slab (R.restrict h₀ hs).label (R.restrict h₀ hs).B) ∧
    slabValue R.spacePhases 0 (some b1) + slabValue R.spacePhases 0 (some b3) +
      slabValue R.spacePhases 0 (some b4) ≤ ENNReal.ofReal (N.Cbuf * D.d) ∧
    (∀ s (h₀ : 0 < s) (hs : s ≤ a), ∀ r ∈ Icc 0 s,
      (∀ j ∈ ReferenceLabel.all, slabValue (R.restrict h₀ hs).spacePhases r j =
        slabValue R.spacePhases r j) ∧ (R.restrict h₀ hs).distortion r = R.distortion r) ∧
    ContinuousOn (R.control M ε d) (Icc 0 a) ∧ MonotoneOn (R.control M ε d) (Icc 0 a) ∧
    (∀ s ∈ Icc 0 a, ∀ α : ℝ, 0 ≤ α → (R.control M ε d s ≤ α ↔ ∀ r ∈ Icc 0 s,
      (∀ j ∈ ReferenceLabel.trial, slabValue R.spacePhases r j ≤
        ENNReal.ofReal (α * ReferenceLabel.bound M ε j)) ∧
      R.distortion r ≤ ENNReal.ofReal (α * d))) ∧
    R.control M ε d 0 ≤ 1 / M := by
  obtain ⟨h₁,h₂,-,h₃⟩ := R.control_test ha hε h hM hd
  exact ⟨⟨_,rfl,R.reference_fields ha hε h⟩,
    ⟨R.regularity ha,fun s h₀ hs => (R.restrict h₀ hs).regularity (hs.trans ha)⟩,
    R.instantaneous,fun s h₀ hs r hr => ⟨fun j hj => R.restrict_value h₀ hs hr hj,
      R.restrict_distortion h₀ hs hr.2⟩,h₁,h₂,h₃,R.control_zero ha hε h hM hd⟩

end

end SelectedProduct

end Curvature.LowReference.Selected
