import Curvature.Bel.Cuts.Identity
import Curvature.Bel.Cuts.Data
import Curvature.Analysis.Partition

/-!
# Signs and passage to the face limits

For `st:fd021-1:closed-divergence` the localizer exists even for an
empty cut. Use nonnegativity of the strip multipliers before taking
any limit. The simultaneous upper bound on the unselected terms is
only needed eventually.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology Classical

noncomputable section

namespace Curvature.Bel.Cuts

variable {ι : Type*} [Fintype ι]

theorem Data.exists_cutoff (d : Data ι) : Nonempty (Cutoff d) := by
  obtain ⟨χ,hχ,hr,hk,hs,⟨W,ho,hm,he⟩,_⟩ :=
    euclidean_cutoff d.compact_D d.openU d.D_sub
  exact ⟨⟨Profile.standard,χ,hχ.contDiffOn,hk,hs,fun x _ => (hr x).1,
    fun x _ => (hr x).2,fun x hx => (ho.eventually_mem (hm hx)).mono he⟩⟩

namespace Cutoff

variable {d : Data ι} (C : Cutoff d) {V : ChartPoint → ChartPoint}

/-- Move a signed input to the other side of the identity and
discard its negative part only after the sign change. -/
theorem signed_le_positive (hV : ContinuousOn V d.U) (i : ι) (m : ℕ) :
    -C.b i m (fun x => -d.action i V x) ≤ C.b i m (fun x => max (d.action i V x) 0) := by
  have hc := d.continuous_action i hV
  rw [b,b,← integral_neg]
  refine integral_mono_ae (C.integrableOn_term i m hc.neg).neg
    (C.integrableOn_term i m (hc.sup continuousOn_const)) ?_
  filter_upwards [ae_restrict_mem d.openU.measurableSet] with x hx
  simp only [term,mul_neg,neg_neg]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (C.multiplier_nonneg i m x hx)

theorem eventual_bound (hV : ContDiffOn ℝ ∞ V d.U) :
    ∀ᶠ m in atTop,
      (∑ i ∈ Finset.univ.filter (· ∈ d.S), C.b i m (fun x => -d.action i V x)) ≤
        (∫ x in d.U, C.A m x * divergence V x) +
        ∑ i ∈ Finset.univ.filter (· ∉ d.S), C.b i m (fun x => max (d.action i V x) 0) := by
  filter_upwards [(C.identity hV).1] with m hm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ d.S)] at hm
  rw [hm,add_assoc]
  apply le_add_of_nonneg_right
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun i _ =>
    neg_le_iff_add_nonneg'.mp (C.signed_le_positive hV.continuousOn i m)

theorem pass (hV : ContDiffOn ℝ ∞ V d.U)
    (selected : ∀ i ∈ d.S, Tendsto (fun m => C.b i m (fun x => -d.action i V x)) atTop
      (𝓝 (∫ x in d.face i, -d.action i V x ∂d.σ i)))
    (unselected : ∀ i ∉ d.S, ∃ T : ℕ → ℝ,
      (∀ᶠ m in atTop, C.b i m (fun x => max (d.action i V x) 0) ≤ T m) ∧
      Tendsto T atTop (𝓝 (∫ x in d.face i, max (d.action i V x) 0 ∂d.σ i))) :
    (∑ i ∈ Finset.univ.filter (· ∈ d.S), ∫ x in d.face i, -d.action i V x ∂d.σ i) ≤
      (∫ x in d.D, divergence V x) +
      ∑ i ∈ Finset.univ.filter (· ∉ d.S), ∫ x in d.face i, max (d.action i V x) 0 ∂d.σ i := by
  choose! T he ht using unselected
  let A := Finset.univ.filter (· ∈ d.S)
  let B := Finset.univ.filter (· ∉ d.S)
  have hl := tendsto_finsetSum (f := fun i m => C.b i m (fun x => -d.action i V x))
    (a := fun i => ∫ x in d.face i, -d.action i V x ∂d.σ i) A
    (fun i hi => selected i (Finset.mem_filter.mp hi).2)
  have hr := tendsto_finsetSum (f := T)
    (a := fun i => ∫ x in d.face i, max (d.action i V x) 0 ∂d.σ i) B
    (fun i hi => ht i (Finset.mem_filter.mp hi).2)
  refine le_of_tendsto_of_tendsto hl ((C.identity hV).2.add hr) ?_
  have hi : ∀ᶠ m in atTop, ∀ i ∈ B, C.b i m (fun x => max (d.action i V x) 0) ≤ T i m :=
    (eventually_all_finset B).mpr fun i hi => he i (Finset.mem_filter.mp hi).2
  filter_upwards [C.eventual_bound hV,hi] with m hm hh
  exact hm.trans (add_le_add_right (Finset.sum_le_sum hh) _)

end Cutoff
end Curvature.Bel.Cuts
