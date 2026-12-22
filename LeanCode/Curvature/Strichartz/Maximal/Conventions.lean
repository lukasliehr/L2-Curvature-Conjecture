import Curvature.Strichartz.Background
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Scalar classes and the two simple tests

Part 6, `st:strichartz-abs-a:conventions`. Use the usual Borel
volume and simple functions with finite-measure support. Retain
the expansion on their nonzero fibres, so the sets in each test
are disjoint, and allow arbitrary overlaps in the converse.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Strichartz

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}

theorem finite_norm {p : ℝ} (hp : 0 < p) (f : X → ℂ) :
    eLpNorm f (ENNReal.ofReal p) μ = (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp.le]

theorem infinite_norm (f : X → ℂ) :
    eLpNorm f ⊤ μ = essSup (fun x => ‖f x‖ₑ) μ := by
  rw [eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]

theorem representative (f : Lp ℂ p μ) :
    Measurable f ∧ MemLp f p μ ∧ ∀ g : X → ℂ, g =ᵐ[μ] f → eLpNorm g p μ = ‖f‖ₑ :=
  ⟨(Lp.stronglyMeasurable f).measurable,Lp.memLp f,fun _ h =>
    (eLpNorm_congr_ae h).trans (Lp.enorm_def f).symm⟩

theorem conjugates :
    ENNReal.HolderConjugate 1 ⊤ ∧ ENNReal.HolderConjugate ⊤ 1 ∧
    ∀ p : ℝ, 1 < p → ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal (p/(p-1))) :=
  ⟨inferInstance,inferInstance,fun _ hp => (Real.HolderConjugate.conjExponent hp).ennrealOfReal⟩

theorem local_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℂ} :
    LocallyIntegrable f volume ↔ AEStronglyMeasurable f volume ∧
      ∀ K : Set E, IsCompact K → (∫⁻ x in K, ‖f x‖ₑ) < ⊤ := by
  constructor
  · intro hf
    exact ⟨hf.aestronglyMeasurable,fun K hK => (hf.integrableOn_isCompact hK).2⟩
  rintro ⟨hf,h⟩
  exact locallyIntegrable_iff.mpr fun K hK => ⟨hf.restrict,h K hK⟩

open scoped Classical in
theorem simple_expansion (g : SimpleFunc X ℂ) (hg : g.FinMeasSupp μ) :
    let S := g.range.erase 0
    (∀ a ∈ S, a ≠ 0 ∧ MeasurableSet (g ⁻¹' {a}) ∧ μ (g ⁻¹' {a}) < ⊤) ∧
    (↑S : Set ℂ).PairwiseDisjoint (fun a => g ⁻¹' {a}) ∧
    ∀ x, g x = ∑ a ∈ S, (g ⁻¹' {a}).indicator (fun _ => a) x := by
  intro S
  refine ⟨fun a ha => ?_,fun a _ b _ hab => ?_,fun x => ?_⟩
  · have hn := (Finset.mem_erase.mp ha).1
    exact ⟨hn,g.measurableSet_fiber a,hg.meas_preimage_singleton_ne_zero hn⟩
  · exact disjoint_left.mpr fun _ h₁ h₂ =>
      hab ((mem_singleton_iff.mp h₁).symm.trans (mem_singleton_iff.mp h₂))
  rw [Finset.sum_eq_single (g x)]
  · exact (indicator_of_mem (show x ∈ g ⁻¹' {g x} from rfl) _).symm
  · exact fun a _ ha => indicator_of_notMem (show x ∉ g ⁻¹' {a} from fun h => ha (Eq.symm h)) _
  intro hn
  have hx : g x = 0 := by
    by_contra h
    exact hn (Finset.mem_erase.mpr ⟨h,g.mem_range_self x⟩)
  simp [hx]

theorem simple_sum {ι : Type*} (S : Finset ι) (a : ι → ℂ) (E : ι → Set X)
    (hm : ∀ i ∈ S, MeasurableSet (E i)) (hf : ∀ i ∈ S, μ (E i) < ⊤) :
    ∃ g : SimpleFunc X ℂ, g.FinMeasSupp μ ∧
      ∀ x, g x = ∑ i ∈ S, (E i).indicator (fun _ => a i) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0,SimpleFunc.finMeasSupp_iff_support.mpr ?_,fun x => by simp⟩
    simp
  | @insert i S hi ih =>
    obtain ⟨g,hg,he⟩ := ih (fun j hj => hm j (Finset.mem_insert_of_mem hj))
      (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    let g₀ := SimpleFunc.piecewise (E i) (hm i (Finset.mem_insert_self _ _))
      (SimpleFunc.const X (a i)) (SimpleFunc.const X 0)
    have h₀ : g₀.FinMeasSupp μ := by
      unfold g₀
      rw [SimpleFunc.finMeasSupp_iff_support,SimpleFunc.support_indicator]
      exact (measure_mono inter_subset_left).trans_lt (hf i (Finset.mem_insert_self _ _))
    refine ⟨g₀+g,h₀.add hg,fun x => ?_⟩
    rw [Finset.sum_insert hi,← he]
    rfl

end Curvature.Strichartz
