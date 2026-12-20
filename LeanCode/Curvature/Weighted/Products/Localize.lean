import Curvature.Weighted.Products.Basic
import Curvature.Sobolev.WeightedEmbedding
import Curvature.Sobolev.ThreeCutoff

/-!
# Local H² representatives and weighted tails

For `sc:weighted:products` (1) use the whole-space H² theorem on compact
truncations. Their continuous representatives coincide pointwise on
the open balls where both cutoffs are one.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology ContDiff

noncomputable section

namespace Curvature.Weighted
open Sobolev

section Localization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Region} {s : ℕ} {f : X → E} {η : X → ℝ} {a : Index} {δ : ℝ} {r : ℝ}

theorem LocalSobolev.const_smul (hf : LocalSobolev Ω s f) (c : ℝ) :
    LocalSobolev Ω s (fun x => c • f x) := by
  refine ⟨hf.localL2.smul_continuous continuousOn_const, fun a => ?_⟩
  obtain ⟨g, hg, hd⟩ := hf.exists_deriv a
  exact ⟨_, hg.smul_continuous continuousOn_const, HasWeakDeriv.smul hd c⟩

@[simp] theorem dilated_top (x : X) (r : ℝ) : dilated ⊤ x r = ⊤ := by
  ext
  simp

theorem LocalSobolev.translated (hf : LocalSobolev ⊤ s f) (x : X) (hr : 0 < r) :
    LocalSobolev ⊤ s (fun y => f (x + r • y)) := by
  simpa only [dilated_top] using hf.dilate x hr

variable [CompleteSpace E]

theorem LocalSobolev.scaled_derivative (hf : LocalSobolev ⊤ s f) (c : ℝ)
    (x : X) (hr : 0 < r) (ha : degree a ≤ s) :
    derivative ⊤ a (fun y => c • f (x + r • y)) =ᵐ[volume]
      fun y => c • r ^ degree a • derivative ⊤ a f (x + r • y) := by
  have hd := HasWeakDeriv.smul (weak_dilate x hr hf.localL2 (hf.partial_local ha)
    (hf.partial ha)) c
  rw [dilated_top, coordinateDirections_length] at hd
  rw [← vol_top]
  exact derivative_unique hd

theorem LocalSobolev.restrict_closedBall (hf : LocalSobolev ⊤ s f)
    (hz : ∀ x, r < ‖x‖ → f x = 0) (ha : degree a ≤ s) :
    eLpNorm (derivative ⊤ a f) 2 (vol ⊤) =
      eLpNorm (derivative ⊤ a f) 2 (volume.restrict (Metric.closedBall 0 r)) := by
  have hz' : f =ᵐ[vol (exterior r)] 0 := by
    filter_upwards [ae_restrict_mem (exterior r).isOpen.measurableSet] with x hx using hz x hx
  have hd := hf.vanish le_top hz' ha
  rw [vol_top, ← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall]
  apply eLpNorm_congr_ae
  filter_upwards [(ae_restrict_iff' (exterior r).isOpen.measurableSet).mp hd] with x hx
  by_cases h : x ∈ Metric.closedBall (0 : X) r
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]
    exact hx (show r < ‖x‖ by simpa [Metric.mem_closedBall] using h)

theorem LocalSobolev.compact_multiplier (hf : LocalSobolev ⊤ s f)
    (hη : ContDiff ℝ ∞ η) (hz : ∀ x, r < ‖x‖ → η x = 0) :
    MemSobolev ⊤ s (fun x => η x • f x) := by
  have h := hf.mul_smooth hη.contDiffOn
  refine ⟨h, unweightedNorm_finite_iff.mpr fun a => ?_⟩
  rw [h.restrict_closedBall (r := r) (fun x hx => by rw [hz x hx, zero_smul])
    (mem_indices.mp a.property)]
  exact (h.derivative_local a _ (subset_univ _) (isCompact_closedBall _ _)).2

/-- Each derivative is integrable over the whole space with its own
weight, so its restricted size on the moving exterior tends to zero. -/
theorem MemWeighted.tail_tendsto (hf : MemWeighted ⊤ s δ f) :
    Tendsto (fun r => weightedNorm (exterior r) s δ f) atTop (𝓝 0) := by
  have hd (a : JetIndex s) : Tendsto (fun r =>
      eLpNorm (weightedPartial (exterior r) δ a.val f) 2 (vol (exterior r)) ^ 2)
      atTop (𝓝 0) := by
    have hm := hf.partial_mem a
    rw [vol_top] at hm
    have ht := tendsto_eLpNorm_tail (by norm_num) (by finiteness) hm
      (fun r => (exterior r : Set X)) (fun r => (exterior r).isOpen.measurableSet)
      (fun _ _ hx => (show _ < _ from hx).le)
    have ht' := (ENNReal.continuous_rpow_const (y := 2)).continuousAt.tendsto.comp ht
    simp only [Function.comp_def, ENNReal.rpow_two, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at ht'
    exact ht'.congr (fun r => congrArg (· ^ 2) (eLpNorm_congr_ae (p := 2)
      (hf.1.weightedPartial_restrict (δ := δ) (V := exterior r) le_top a).symm))
  have hs : Tendsto (fun r => normSq (exterior r) s δ f) atTop (𝓝 0) := by
    simpa only [normSq, Finset.sum_const_zero] using!
      tendsto_finsetSum (a := fun _ : JetIndex s => (0 : ℝ≥0∞)) Finset.univ (fun i _ => hd i)
  have ht := (ENNReal.continuous_rpow_const (y := 1 / 2)).continuousAt.tendsto.comp hs
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at ht
  exact ht

end Localization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : X → E}

/-- Countable gluing of the continuous representatives of truncations. -/
theorem LocalSobolev.exists_continuous_two (hf : LocalSobolev ⊤ 2 f) :
    ∃! g : X → E, Continuous g ∧ g =ᵐ[volume] f := by
  have h (n : ℕ) : ∃ g : X → E, Continuous g ∧
      g =ᵐ[vol (ball (n + 1))] f := by
    have ht := truncation_properties (show 0 < (n : ℝ) + 1 by positivity)
    obtain ⟨g, hg, he, _⟩ := (hf.compact_multiplier ht.1
      (r := 2 * (n + 1)) (fun x hx => ht.2.2.2.2 x hx.le)).exists_continuous_two
    refine ⟨g, hg, ?_⟩
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem (ball (n + 1)).isOpen.measurableSet]
      with x hx hxn
    rw [hx, ht.2.2.2.1 x (le_of_lt hxn), one_smul]
  choose g hg he using h
  let G (x : X) := g ⌈‖x‖⌉₊ x
  have heq (n : ℕ) : EqOn G (g n) (ball (n + 1)) := by
    intro x hx
    let m := ⌈‖x‖⌉₊
    let U : Region := ball (m + 1) ⊓ ball (n + 1)
    have hm : g m =ᵐ[vol U] f := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_left (s := (ball (m + 1) : Set X))) (he m)
    have hn : g n =ᵐ[vol U] f := ae_restrict_of_ae_restrict_of_subset inter_subset_right (he n)
    exact Measure.eqOn_of_ae_eq (hm.trans hn.symm) (hg m).continuousOn (hg n).continuousOn
      (by rw [U.isOpen.interior_eq]; exact subset_closure)
      (show x ∈ (U : Set X) from ⟨show ‖x‖ < (m : ℝ) + 1 from
        (Nat.le_ceil _).trans_lt (by linarith), hx⟩)
  have hG : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro x
    let m := ⌈‖x‖⌉₊
    exact (hg m).continuousAt.congr ((heq m).symm.eventuallyEq_of_mem
      ((ball (m + 1)).isOpen.mem_nhds (show ‖x‖ < (m : ℝ) + 1 from
        (Nat.le_ceil _).trans_lt (by linarith))))
  have hF : G =ᵐ[volume] f := by
    filter_upwards [ae_all_iff.mpr (fun n : ℕ =>
      (ae_restrict_iff' (ball (n + 1)).isOpen.measurableSet).mp (he n))] with x hx
    exact hx ⌈‖x‖⌉₊ (show ‖x‖ < (⌈‖x‖⌉₊ : ℝ) + 1 from
        (Nat.le_ceil _).trans_lt (by linarith))
  exact ⟨G, ⟨hG, hF⟩, fun g hg => (hg.1.ae_eq_iff_eq volume hG).mp (hg.2.trans hF.symm)⟩

end Curvature.Weighted
