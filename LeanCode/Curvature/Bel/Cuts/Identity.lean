import Curvature.Bel.Cuts.Differentiate

/-!
# The cutoff divergence identity

Lemma 19.34 (`st:fd021-1:cutoff-identity`). The finite product is
one on every closed cut point, including ties. Outside the cut one
factor vanishes eventually. The dominating function only uses the
divergence on the compact support of the localizer.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Bel.Cuts.Cutoff

variable {ι : Type*} [Fintype ι] {d : Data ι} (C : Cutoff d) {x : ChartPoint}
    {V : ChartPoint → ChartPoint}

theorem A_zero (m : ℕ) (hx : x ∉ tsupport C.χ) : C.A m x = 0 := by
  rw [A,image_eq_zero_of_notMem_tsupport hx,zero_mul]

theorem A_one (m : ℕ) (hx : x ∈ d.D) : C.A m x = 1 := by
  rw [A,(C.near x hx).eq_of_nhds,Finset.prod_eq_one (fun i _ => C.factor_one i m (hx.2 i)),
    one_mul]

theorem A_eventually (hx : x ∈ d.U) :
    ∀ᶠ m in atTop, C.A m x = d.D.indicator (fun _ => (1 : ℝ)) x := by
  by_cases hd : x ∈ d.D
  · rw [indicator_of_mem hd]
    exact .of_forall fun m => C.A_one m hd
  rw [indicator_of_notMem hd]
  have h : ¬ ∀ i, 0 ≤ d.f i x := fun h => hd ⟨hx,h⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hw := ((width_zero d.S i).neg)
  rw [neg_zero] at hw
  filter_upwards [hw.eventually (lt_mem_nhds hi)] with m hm
  rw [A,Finset.prod_eq_zero (Finset.mem_univ i) (C.factor_zero i m (le_of_lt hm)),mul_zero]

theorem bulk_integrable (hV : ContDiffOn ℝ ∞ V d.U) (m : ℕ) :
    IntegrableOn (fun x => C.A m x * divergence V x) d.U := by
  have hc := (C.smooth_A m).continuousOn.mul (divergence_continuous d.openU hV)
  have hi := (hc.mono C.sub).integrableOn_compact (μ := volume) C.compact
  refine (hi.integrable_indicator (isClosed_tsupport _).measurableSet).integrableOn.congr_fun
    ?_ d.openU.measurableSet
  intro x _
  by_cases hx : x ∈ tsupport C.χ
  · exact indicator_of_mem hx _
  · dsimp only; rw [indicator_of_notMem hx,C.A_zero m hx,zero_mul]

theorem bulk_limit (hV : ContDiffOn ℝ ∞ V d.U) :
    Tendsto (fun m => ∫ x in d.U, C.A m x * divergence V x) atTop
      (𝓝 (∫ x in d.D, divergence V x)) := by
  have hi := ((divergence_continuous d.openU hV).mono C.sub).integrableOn_compact
    (μ := volume) C.compact
  have hnorm : IntegrableOn (fun x => ‖divergence V x‖) (tsupport C.χ) volume := hi.norm
  have hb := hnorm.integrable_indicator (isClosed_tsupport _).measurableSet
  rw [← Measure.restrict_restrict_of_subset d.D_sub (μ := volume),
    ← integral_indicator d.compact_D.measurableSet]
  apply tendsto_integral_of_dominated_convergence _
    (fun m => (C.bulk_integrable hV m).aestronglyMeasurable) hb.integrableOn
  · intro m
    filter_upwards [ae_restrict_mem d.openU.measurableSet] with x hx
    by_cases hk : x ∈ tsupport C.χ
    · obtain ⟨h₁,h₂⟩ := C.A_bounds m hx
      rw [indicator_of_mem hk,norm_mul,Real.norm_of_nonneg h₁]
      exact mul_le_of_le_one_left (norm_nonneg _) h₂
    · rw [indicator_of_notMem hk,C.A_zero m hk,zero_mul,norm_zero]
  · filter_upwards [ae_restrict_mem d.openU.measurableSet] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [C.A_eventually hx] with m hm
    rw [hm]
    by_cases hd : x ∈ d.D
    · rw [indicator_of_mem hd,indicator_of_mem hd,one_mul]
    · rw [indicator_of_notMem hd,indicator_of_notMem hd,zero_mul]

theorem identity (hV : ContDiffOn ℝ ∞ V d.U) :
    (∀ᶠ m in atTop, (∫ x in d.U, C.A m x * divergence V x) =
      ∑ i, C.b i m (fun x => -d.action i V x)) ∧
    Tendsto (fun m => ∫ x in d.U, C.A m x * divergence V x) atTop
      (𝓝 (∫ x in d.D, divergence V x)) := by
  refine ⟨?_,C.bulk_limit hV⟩
  filter_upwards [C.derivative_A V] with m hm
  let B (i : ι) := C.term i m (fun x => -d.action i V x)
  have hi (i : ι) (_ : i ∈ Finset.univ) : IntegrableOn (B i) d.U :=
    C.integrableOn_term i m (d.continuous_action i hV.continuousOn).neg
  have he : EqOn (divergence (fun y => C.A m y • V y))
      (fun x => C.A m x * divergence V x - ∑ i, B i x) d.U := by
    intro x hx
    have hh := d.openU.mem_nhds hx
    rw [divergence_smul (((C.smooth_A m).contDiffAt hh).differentiableAt (by simp))
      ((hV.contDiffAt hh).differentiableAt (by simp)),hm x hx]
    rfl
  have hz := compact_divergence (V := fun y => C.A m y • V y)
    ((C.smooth_A m).smul hV) d.openU C.compact C.sub
    (fun x hx => by rw [C.A_zero m hx,zero_smul])
  rw [setIntegral_congr_fun d.openU.measurableSet he,
    integral_sub (C.bulk_integrable hV m) (integrable_finsetSum _ hi),integral_finsetSum _ hi,
    sub_eq_zero] at hz
  exact hz

end Curvature.Bel.Cuts.Cutoff
