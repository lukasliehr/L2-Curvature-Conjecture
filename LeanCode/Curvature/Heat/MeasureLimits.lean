import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Norm-dominated simple functions and common subsequences

Part 5, `st:fm024-1:measure-limits`. Approximate the length from below
and the normalized vector in the closed unit ball. Their product is
finite-valued and has the exact required pointwise upper bound.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Heat

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

section Approximation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Y → V}

private theorem simple_strong (hf : StronglyMeasurable f) :
    ∃ s : ℕ → SimpleFunc Y V, (∀ n y, ‖s n y‖ ≤ ‖f y‖) ∧
      ∀ y, Tendsto (fun n => s n y) atTop (𝓝 (f y)) := by
  let r (y) := ‖f y‖ₑ
  let g (y) := NormedSpace.normalize (f y)
  have hr : Measurable r := hf.enorm
  have hg : StronglyMeasurable g := hf.norm.measurable.inv.stronglyMeasurable.smul hf
  have hb (y) : ‖g y‖ ≤ 1 := by
    by_cases h : f y = 0
    · simp [g,h]
    · exact (NormedSpace.norm_normalize h).le
  let s (n : ℕ) := ((SimpleFunc.eapprox r n).pair (hg.approxBounded 1 n)).map
    (fun z => z.1.toReal • z.2)
  have he (n y) : s n y = (SimpleFunc.eapprox r n y).toReal • hg.approxBounded 1 n y := rfl
  refine ⟨s,fun n y => ?_,fun y => ?_⟩
  · have hl : SimpleFunc.eapprox r n y ≤ r y :=
      (le_iSup (fun k => SimpleFunc.eapprox r k y) n).trans_eq (SimpleFunc.iSup_eapprox_apply hr y)
    rw [he, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (mul_le_of_le_one_right ENNReal.toReal_nonneg
      (hg.norm_approxBounded_le zero_le_one n y)).trans
        ((ENNReal.toReal_mono (show r y ≠ ∞ from enorm_ne_top) hl).trans_eq (toReal_enorm _))
  · have ht := (ENNReal.tendsto_toReal (show r y ≠ ∞ from enorm_ne_top)).comp (SimpleFunc.tendsto_eapprox hr y)
    have h := ht.smul (hg.tendsto_approxBounded_of_norm_le (hb y))
    simpa only [r, g, toReal_enorm, NormedSpace.norm_smul_normalize, Function.comp_def, he] using h

/-- All pointwise norm inequalities hold on the same conull set. -/
theorem simple_approximation (hf : AEStronglyMeasurable f ν) :
    ∃ s : ℕ → SimpleFunc Y V, ∀ᵐ y ∂ν,
      (∀ n, ‖s n y‖ ≤ ‖f y‖) ∧ Tendsto (fun n => s n y) atTop (𝓝 (f y)) := by
  obtain ⟨s,hb,ht⟩ := simple_strong hf.stronglyMeasurable_mk
  refine ⟨s, ?_⟩
  filter_upwards [hf.ae_eq_mk] with y hy
  rw [hy]
  exact ⟨fun n => hb n y, ht y⟩

end Approximation

section Subsequences

variable {V : Type*} [NormedAddCommGroup V] {p : ℝ≥0∞}
    {f : ℕ → Y → V} {g : Y → V}

theorem convergence_in_measure (hp : 1 ≤ p) (hf : ∀ n, MemLp (f n) p ν)
    (hg : MemLp g p ν) (ht : Tendsto (fun n => lpNorm (f n - g) p ν) atTop (𝓝 0)) :
    TendstoInMeasure ν f atTop g := by
  have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  simp only [Function.comp_def, ENNReal.ofReal_zero,
    ofReal_lpNorm ((hf _).sub hg)] at he
  exact tendstoInMeasure_of_tendsto_eLpNorm
    (one_pos.trans_le hp).ne' (fun n => (hf n).1) hg.1 he

theorem subsequence (hp : 1 ≤ p) (hf : ∀ n, MemLp (f n) p ν) (hg : MemLp g p ν)
    (ht : Tendsto (fun n => lpNorm (f n - g) p ν) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ y ∂ν, Tendsto (fun n => f (k n) y) atTop (𝓝 (g y)) :=
  (convergence_in_measure hp hf hg ht).exists_seq_tendsto_ae

variable {ι : Type*} {W : ι → Type*} [∀ i, NormedAddCommGroup (W i)]
    {u : ∀ i, ℕ → Y → W i} {v : ∀ i, Y → W i}

theorem common_in_measure (s : Finset ι) (h : ∀ i ∈ s, TendstoInMeasure ν (u i) atTop (v i)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ y ∂ν,
      ∀ i ∈ s, Tendsto (fun n => u i (k n) y) atTop (𝓝 (v i y)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, .of_forall fun _ _ hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert i s hi ih =>
    obtain ⟨k,hk,hk'⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have ht : TendstoInMeasure ν (u i ∘ k) atTop (v i) :=
      fun ε hε => (h i (Finset.mem_insert_self _ _) ε hε).comp hk.tendsto_atTop
    obtain ⟨l,hl,hl'⟩ := ht.exists_seq_tendsto_ae
    refine ⟨k ∘ l, hk.comp hl, ?_⟩
    filter_upwards [hk',hl'] with y hy hy'
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hy'
    · exact (hy j hj).comp hl.tendsto_atTop

/-- The factor spaces and exponents can vary. The empty family is allowed. -/
theorem common_subsequence [Fintype ι] {q : ι → ℝ≥0∞}
    (hq : ∀ i, 1 ≤ q i) (hu : ∀ i n, MemLp (u i n) (q i) ν)
    (hv : ∀ i, MemLp (v i) (q i) ν)
    (ht : ∀ i, Tendsto (fun n => lpNorm (u i n - v i) (q i) ν) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ y ∂ν,
      ∀ i, Tendsto (fun n => u i (k n) y) atTop (𝓝 (v i y)) := by
  simpa only [Finset.mem_univ, forall_const] using
    common_in_measure (u := u) (v := v) Finset.univ
      (fun i _ => convergence_in_measure (hq i) (hu i) (hv i) (ht i))

end Subsequences
end Curvature.Heat
