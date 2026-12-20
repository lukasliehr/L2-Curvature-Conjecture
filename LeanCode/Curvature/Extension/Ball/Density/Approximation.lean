import Curvature.Extension.Ball.Density.Calculus
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Approximation in the ordered derivative norms

For Lemma 4.31, one sequence of global smooth maps approximates the
field, the first derivative tuple and, when requested, the full ordered
Hessian. Tests give closure of the weak derivatives for every finite
exponent at least one.
-/

noncomputable section

open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology Distributions

namespace Curvature.Extension.Ball.Density

open Sobolev

variable {d k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} {c : Domain d} {R : ℝ} {μ : Measure (Domain d)}
    {f g : Domain d → E} {G : Domain d → Gradient d E} {T : Domain d → Hessian d E}

theorem norm_gradient_le_sum (u : Gradient d E) : ‖u‖ ≤ ∑ j, ‖u j‖ := by
  let v := fun j ↦ (PiLp.single 2 j (u j) : Gradient d E)
  have he : u = ∑ j, v j := by
    ext i
    let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ E) i
    change u i = L (∑ j, v j)
    rw [map_sum, Finset.sum_eq_single i]
    · simp [L,v]
    · intro j _ hj
      simp [L,v,Ne.symm hj]
    · simp
  exact (congrArg norm he).le.trans ((norm_sum_le _ _).trans_eq
    (Finset.sum_congr rfl fun j _ ↦ PiLp.norm_single _ _ _ _))

theorem eLpNorm_gradient_le_sum (hp : 1 ≤ p)
    (hm : ∀ i, AEStronglyMeasurable (fun x ↦ G x i) μ) :
    eLpNorm G p μ ≤ ∑ j, eLpNorm (fun x ↦ G x j) p μ := by
  let v := fun i x ↦ ‖G x i‖
  calc
    _ ≤ eLpNorm (∑ j, v j) p μ := by
      refine eLpNorm_mono fun x ↦ ?_
      rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      exact norm_gradient_le_sum _
    _ ≤ _ := (eLpNorm_sum_le (f := v) (fun i _ ↦ (hm i).norm) hp).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ eLpNorm_norm _)

theorem tendsto_gradient_of_entries (hp : 1 ≤ p) {A : ℕ → Domain d → Gradient d E}
    (hm : ∀ n i, AEStronglyMeasurable (fun x ↦ A n x i) μ)
    (ht : ∀ i, Tendsto (fun n ↦ eLpNorm (fun x ↦ A n x i) p μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (A n) p μ) atTop (𝓝 0) := by
  have he := tendsto_finsetSum (a := fun _ ↦ (0 : ℝ≥0∞)) Finset.univ (fun i _ ↦ ht i)
  rw [Finset.sum_const_zero] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ ↦ zero_le) fun n ↦ eLpNorm_gradient_le_sum hp (hm n)

theorem ordered_approximation [CompleteSpace E] (_hk : k = 1 ∨ k = 2)
    (hR : 0 < R) (hp : 1 ≤ p) (hpt : p < ⊤)
    (hf : MemLp f p (volume.restrict (ball c R)))
    (hg : MemLp G p (volume.restrict (ball c R)))
    (ht : MemLp T p (volume.restrict (ball c R)))
    (hw : HasWeakGradient (BallApprox.domain c R) f G)
    (hw' : k = 2 → ∀ i j, HasWeakDeriv volume (BallApprox.domain c R)
      [axis i, axis j] f (fun x ↦ T x i j)) :
    ∃ F : ℕ → Domain d → E, (∀ n, ContDiff ℝ ∞ (F n)) ∧
      Tendsto (fun n ↦ eLpNorm (F n - f) p (volume.restrict (ball c R))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (D₁ (F n) - G) p (volume.restrict (ball c R))) atTop (𝓝 0) ∧
      (k = 2 → Tendsto (fun n ↦ eLpNorm (D₂ (F n) - T) p
        (volume.restrict (ball c R))) atTop (𝓝 0)) := by
  obtain ⟨ρ, hρ, -⟩ := exists_unit_mollifier (V := Domain d)
  let u := fun n : ℕ ↦ 1 - 1 / (((n+1 : ℕ) : ℝ) + 1)
  have hu (n) : 0 < u n := by
    unfold u
    rw [sub_pos, div_lt_one (by positivity)]
    simp
    positivity
  have hu' : Tendsto u atTop (𝓝 1) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [u, Function.comp_def, sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub h
  have hr (n) : 0 < (1-u n) * R := by unfold u; rw [sub_sub_cancel]; positivity
  let F := fun n ↦ (ρ.convolve (hr n) ((ball c R).indicator f)) ∘ BallApprox.shrink c (u n)
  have hfi := ((memLp_indicator_iff_restrict measurableSet_ball).mpr hf).locallyIntegrable hp
  have hF (n) : ContDiff ℝ ∞ (F n) :=
    (ρ.contDiff_convolve (hr n) hfi).comp (by unfold BallApprox.shrink; fun_prop)
  refine ⟨F, hF, BallApprox.tendsto_directional ρ hρ hp hpt hf hf
    (HasWeakDeriv.refl hw.1) hu hu' hr, ?_, ?_⟩
  · apply tendsto_gradient_of_entries hp
    · intro n i
      have hh := D₁_continuous (hF n)
      exact ((PiLp.continuous_apply 2 _ i).comp hh).aestronglyMeasurable.sub (hg.eval_piLp i).1
    · exact fun i ↦ BallApprox.tendsto_directional ρ hρ hp hpt hf (hg.eval_piLp i)
        (hw.2 i) hu hu' hr
  · intro hk'
    apply tendsto_gradient_of_entries hp
    · intro n i
      have hh := D₂_continuous (hF n)
      exact ((PiLp.continuous_apply 2 _ i).comp hh).aestronglyMeasurable.sub (ht.eval_piLp i).1
    intro i
    apply tendsto_gradient_of_entries hp
    · intro n j
      have hh := (PiLp.continuous_apply 2 _ i).comp (D₂_continuous (hF n))
      exact ((PiLp.continuous_apply 2 _ j).comp hh).aestronglyMeasurable.sub
        ((ht.eval_piLp i).eval_piLp j).1
    intro j
    have h := BallApprox.tendsto_directional ρ hρ hp hpt hf ((ht.eval_piLp i).eval_piLp j)
      (hw' hk' i j) hu hu' hr
    have he (n) : directional [axis i, axis j] (F n) = fun x ↦ D₂ (F n) x i j :=
      funext fun _ ↦ H_apply (hF n).contDiffAt _ _
    change Tendsto (fun n ↦ eLpNorm (directional [axis i, axis j] (F n) -
      fun x ↦ T x i j) p (volume.restrict (ball c R))) atTop (𝓝 0) at h
    simp_rw [he] at h
    exact h

variable {F V : ℕ → Domain d → E} {A : ℕ → Domain d → Gradient d E}
    {B : ℕ → Domain d → Hessian d E}

private theorem test_integral_tendsto (hp : 1 ≤ p) (hpt : p < ⊤)
    (hf : MemLp f p) (hm : ∀ n, LocallyIntegrableOn (F n) univ)
    (hF : Tendsto (fun n ↦ eLpNorm (F n - f) p volume) atTop (𝓝 0))
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (Domain d)), ℝ)) :
    Tendsto (fun n ↦ ∫ x, φ x • F n x) atTop (𝓝 (∫ x, φ x • f x)) := by
  let ν := (volume : Measure (Domain d)).restrict (tsupport φ)
  have hc : IsCompact (tsupport φ) := φ.hasCompactSupport
  have hν : ν univ < ⊤ := by rw [Measure.restrict_apply_univ]; exact hc.measure_lt_top
  have hf' : LocallyIntegrableOn f univ := (hf.locallyIntegrable hp).locallyIntegrableOn _
  obtain ⟨C,hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  let r := 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal
  have hr : 0 ≤ r := sub_nonneg.mpr (one_div_le_one_div_of_le
    (by norm_num) (ENNReal.toReal_mono hpt.ne hp))
  have h₁ := ENNReal.Tendsto.mul_const (b := ν univ ^ r)
    hF (Or.inr (ENNReal.rpow_ne_top_of_nonneg hr hν.ne))
  rw [zero_mul] at h₁
  have h₂ := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) h₁
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h₂
  rw [tendsto_iff_enorm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
    (fun _ ↦ zero_le) ?_
  intro n
  have hi : Integrable (F n) ν :=
    (hm n).integrableOn_compact_subset (subset_univ _) hc
  have ho : (∫ x, φ x • F n x - φ x • f x) = ∫ x, φ x • (F n - f) x ∂ν := by
    simp only [Pi.sub_apply, smul_sub]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul, sub_self]
  dsimp only
  rw [← integral_sub (integrable_test_smul (hm n) φ) (integrable_test_smul hf' φ), ho]
  apply (enorm_integral_le_lintegral_enorm _).trans
  rw [← eLpNorm_one_eq_lintegral_enorm]
  apply (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := F n - f)
    (c := C) (Eventually.of_forall fun x ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)) _).trans
  apply mul_le_mul_right
  apply (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp
    (hi.aestronglyMeasurable.sub (hf.restrict _).1)).trans
  exact mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _

/-- Weak derivatives of any fixed directional order are closed under
strong Lᵖ convergence, including p = 1. -/
theorem directional_closed {vs : List (Domain d)} (hp : 1 ≤ p) (hpt : p < ⊤)
    (hf : MemLp f p) (hg : MemLp g p)
    (hw : ∀ n, HasWeakDeriv volume ⊤ vs (F n) (V n))
    (hF : Tendsto (fun n ↦ eLpNorm (F n - f) p volume) atTop (𝓝 0))
    (hV : Tendsto (fun n ↦ eLpNorm (V n - g) p volume) atTop (𝓝 0)) :
    HasWeakDeriv volume ⊤ vs f g := by
  refine ⟨(hf.locallyIntegrable hp).locallyIntegrableOn _,
    (hg.locallyIntegrable hp).locallyIntegrableOn _, fun φ ↦ ?_⟩
  have h₁ := test_integral_tendsto hp hpt hg (fun n ↦ (hw n).target) hV φ
  have h₂ := (test_integral_tendsto hp hpt hf (fun n ↦ (hw n).source) hF
    (testD vs φ)).const_smul ((-1 : ℝ) ^ vs.length)
  exact tendsto_nhds_unique h₁ (h₂.congr fun n ↦ ((hw n).equation φ).symm)

omit [NormedSpace ℝ E] in
theorem tendsto_entry (hA : Tendsto (fun n ↦ eLpNorm (A n - G) p μ) atTop (𝓝 0))
    (i : Fin d) : Tendsto
      (fun n ↦ eLpNorm ((fun x ↦ A n x i) - fun x ↦ G x i) p μ) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA
    (fun _ ↦ zero_le) fun n ↦ eLpNorm_mono fun x ↦ PiLp.norm_apply_le ((A n - G) x) i

theorem gradient_closed (hp : 1 ≤ p) (hpt : p < ⊤)
    (hf : MemLp f p) (hg : MemLp G p)
    (hw : ∀ n, HasWeakGradient ⊤ (F n) (A n))
    (hF : Tendsto (fun n ↦ eLpNorm (F n - f) p volume) atTop (𝓝 0))
    (hA : Tendsto (fun n ↦ eLpNorm (A n - G) p volume) atTop (𝓝 0)) :
    HasWeakGradient ⊤ f G :=
  ⟨(hf.locallyIntegrable hp).locallyIntegrableOn _, fun i ↦
    directional_closed hp hpt hf (hg.eval_piLp i) (fun n ↦ (hw n).2 i)
      hF (tendsto_entry hA i)⟩

theorem hessian_closed (hp : 1 ≤ p) (hpt : p < ⊤)
    (hf : MemLp f p) (ht : MemLp T p)
    (hw : ∀ n i j, HasWeakDeriv volume ⊤ [axis i, axis j] (F n) (fun x ↦ B n x i j))
    (hF : Tendsto (fun n ↦ eLpNorm (F n - f) p volume) atTop (𝓝 0))
    (hB : Tendsto (fun n ↦ eLpNorm (B n - T) p volume) atTop (𝓝 0)) :
    ∀ i j, HasWeakDeriv volume ⊤ [axis i, axis j] f (fun x ↦ T x i j) :=
  fun i j ↦ directional_closed hp hpt hf ((ht.eval_piLp i).eval_piLp j)
    (fun n ↦ hw n i j) hF (tendsto_entry (tendsto_entry hB i) j)

omit [NormedSpace ℝ E] in
/-- Completeness, returned as a single measurable representative. -/
theorem exists_limit [CompleteSpace E] (hp : 1 ≤ p) (hG : ∀ n, MemLp (F n) p)
    (h : Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (F q.1 - F q.2) p volume) atTop (𝓝 0)) :
    ∃ g : Domain d → E, MemLp g p ∧
      Tendsto (fun n ↦ eLpNorm (F n - g) p volume) atTop (𝓝 0) := by
  letI : Fact (1 ≤ p) := ⟨hp⟩
  let u := fun n ↦ (hG n).toLp _
  have hu : CauchySeq u := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [ENNReal.toReal_zero] at ht
    apply ht.congr
    intro q
    dsimp only [u, Function.comp_apply]
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hu
  refine ⟨v,Lp.memLp v,((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hv).congr ?_⟩
  exact fun n ↦ eLpNorm_congr_ae ((hG n).coeFn_toLp.sub EventuallyEq.rfl)

end Curvature.Extension.Ball.Density
