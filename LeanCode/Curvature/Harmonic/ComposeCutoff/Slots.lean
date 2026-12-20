import Curvature.Harmonic.Mixed

/-!
# Mixed convergence tested on ordered tuples

For `st:fd019-2:compose-cutoff` the classical array on a difference
is the difference of the component derivatives. We use this only on
the given open set and only for indices where the maps are smooth.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Harmonic.Mixed

open LimitNotation
open Weighted (StringIndex)
open Sobolev.Morrey (supSize)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set X} {f : ℕ → X → E} {u v : X → E} {m : ℕ}

/-- The classical derivative on the ordered coordinate vectors. -/
def slot (σ : StringIndex m) (u : X → E) (x : X) :=
  iteratedFDeriv ℝ m u x (fun i => Sobolev.axis (σ i))

theorem slot_zero (σ : StringIndex 0) (u : X → E) : slot σ u = u :=
  funext fun _ => iteratedFDeriv_zero_apply _

theorem slot_continuousAt {x : X} (hu : ContDiffAt ℝ ∞ u x) (σ : StringIndex m) :
    ContinuousAt (slot σ u) x :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => X) E
    (fun i => Sobolev.axis (σ i))).continuous.continuousAt.comp
      (hu.continuousAt_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl m))

theorem slot_continuous (ho : IsOpen O) (hu : ContDiffOn ℝ ∞ u O) (σ : StringIndex m) :
    ContinuousOn (slot σ u) O :=
  fun _ hx => (slot_continuousAt (hu.contDiffAt (ho.mem_nhds hx)) σ).continuousWithinAt

theorem classical_eq_slot (ho : IsOpen O) (hu : ContDiffOn ℝ ∞ u O) (σ : StringIndex m)
    {x : X} (hx : x ∈ O) : classicalArray m u x σ = slot σ u x := by
  have hm := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have h := Sobolev.directional_eq_iteratedFDeriv ho (hu.of_le hm) le_rfl
    (fun i => Sobolev.axis (σ i)) hx
  change Sobolev.directional (Weighted.directions σ) u x = _
  rw [Weighted.directions, List.map_ofFn]
  exact h

theorem classical_sub (ho : IsOpen O) (hv : ContDiffOn ℝ ∞ v O) (hu : ContDiffOn ℝ ∞ u O)
    (σ : StringIndex m) {x : X} (hx : x ∈ O) :
    classicalArray m (v - u) x σ = slot σ v x - slot σ u x := by
  rw [classical_eq_slot (u := v - u) ho (hv.sub hu) σ hx, slot]
  have hm := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  rw [iteratedFDeriv_sub_apply ((hv.of_le hm).contDiffAt (ho.mem_nhds hx))
    ((hu.of_le hm).contDiffAt (ho.mem_nhds hx))]
  rfl

theorem uniform_slot (h : Mixed O f u) (ho : IsOpen O)
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) O) (hu : ContDiffOn ℝ ∞ u O)
    (hm : m ≤ 2) (σ : StringIndex m) :
    TendstoUniformlyOn (fun n => slot σ (f n)) (slot σ u) atTop O := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hf, (h.sup m hm).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))]
    with n hn hb x hx
  have he := (PiLp.enorm_apply_le (classicalArray m (f n - u) x) σ).trans_lt
    (lt_of_le_of_lt (le_iSup₂_of_le x hx le_rfl) hb)
  rw [classical_sub ho hn hu σ hx, ← ofReal_norm] at he
  rw [dist_comm, dist_eq_norm]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp he

theorem two_slot (h : Mixed O f u) (ho : IsOpen O)
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) O) (hu : ContDiffOn ℝ ∞ u O)
    (hm : m ≤ 3) (σ : StringIndex m) :
    Tendsto (fun n => eLpNorm (slot σ (f n) - slot σ u) 2 (volume.restrict O)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h.two m hm)
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hf] with n hn
  apply eLpNorm_mono_ae
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  rw [Pi.sub_apply, ← classical_sub ho hn hu σ hx]
  exact PiLp.norm_apply_le _ _

omit [NormedSpace ℝ E] in
theorem sup_of_uniform (h : TendstoUniformlyOn f u atTop O) :
    Tendsto (fun n => supSize O (f n - u)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨δ,_,hδ,hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ (ENNReal.ofReal_pos.mp hδ)] with n hn
  refine iSup₂_le fun x hx => ?_
  rw [← ofReal_norm, Pi.sub_apply, ← dist_eq_norm, dist_comm]
  exact (ENNReal.ofReal_le_ofReal (hn x hx).le).trans hδε.le

omit [NormedSpace ℝ E] in
private theorem array_le_sum (A : Array E m) : ‖A‖ ≤ ∑ σ, ‖A σ‖ := by
  apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,sq,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => ‖A j‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ _)) (norm_nonneg _)

private theorem component_bound (ho : IsOpen O) (hv : ContDiffOn ℝ ∞ v O)
    (hu : ContDiffOn ℝ ∞ u O) {x : X} (hx : x ∈ O) :
    ‖classicalArray m (v - u) x‖ ≤ ∑ σ : StringIndex m, ‖(slot σ v - slot σ u) x‖ := by
  refine (array_le_sum _).trans_eq ?_
  simp only [classical_sub ho hv hu _ hx, Pi.sub_apply]

theorem of_slots (ho : IsOpen O) (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) O)
    (hu : ContDiffOn ℝ ∞ u O)
    (hs : ∀ m ≤ 2, ∀ σ : StringIndex m,
      TendstoUniformlyOn (fun n => slot σ (f n)) (slot σ u) atTop O)
    (ht : ∀ m ≤ 3, ∀ σ : StringIndex m, Tendsto (fun n =>
      eLpNorm (slot σ (f n) - slot σ u) 2 (volume.restrict O)) atTop (𝓝 0)) :
    Mixed O f u := by
  constructor
  · intro j hj
    have H := tendsto_finsetSum Finset.univ fun σ _ => sup_of_uniform (hs j hj σ)
    rw [Finset.sum_const_zero] at H
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [hf] with n hn
    refine iSup₂_le fun x hx => ?_
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (component_bound ho hn hu hx)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [ofReal_norm]
    exact le_iSup₂_of_le x hx le_rfl
  · intro j hj
    have H := tendsto_finsetSum Finset.univ fun σ _ => ht j hj σ
    rw [Finset.sum_const_zero] at H
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [hf] with n hn
    let B (σ : StringIndex j) := fun x => ‖(slot σ (f n) - slot σ u) x‖
    have hm (σ) : AEStronglyMeasurable (B σ) (volume.restrict O) :=
      ((slot_continuous ho hn σ).sub (slot_continuous ho hu σ)).norm.aestronglyMeasurable
        ho.measurableSet
    refine le_trans (eLpNorm_mono_ae_real (g := ∑ σ, B σ) ?_) ?_
    · filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      rw [Finset.sum_apply]
      exact component_bound ho hn hu hx
    · simpa only [B, eLpNorm_norm] using eLpNorm_sum_le (f := B) (s := Finset.univ)
        (fun σ _ => hm σ) (by norm_num : (1:ℝ≥0∞) ≤ 2)

end Curvature.Harmonic.Mixed
