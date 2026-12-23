import Curvature.Sobolev.ThreeSmooth
import Curvature.Measure.Mollifier.H1
import Curvature.Measure.Mollifier.Product

/-!
# Compact smooth maps are dense in `H¹`

Item 6 of `st:restart:completed-wave:background`, in every dimension. Multiply by a scaled
cutoff, whose derivatives cost `C / R`, and mollify the product. Weak derivatives use real tests,
so a complex target is covered by its underlying real space.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Restart.Completed.Background

open Sobolev

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- The scaled cutoff in any dimension. -/
def scaled (R : ℝ) (x : Domain d) : ℝ := cutoff (R⁻¹ • x)

theorem scaled_smooth (R : ℝ) : ContDiff ℝ ∞ (scaled (d := d) R) :=
  cutoff_smooth.comp (f := fun x : Domain d => R⁻¹ • x) (by fun_prop)

theorem scaled_compact {R : ℝ} (hR : 0 < R) : HasCompactSupport (scaled (d := d) R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2*R)) ?_
  refine Function.support_subset_iff'.mpr fun x hx => cutoff_zero ?_
  rw [norm_smul,Real.norm_of_nonneg (by positivity),le_inv_mul_iff₀ hR,mul_comm]
  exact le_of_not_ge (by simpa [Metric.mem_closedBall] using hx)

theorem scaled_range (R : ℝ) (x : Domain d) : 0 ≤ scaled R x ∧ scaled R x ≤ 1 :=
  ⟨cutoff_nonneg _,cutoff_le_one _⟩

theorem scaled_tendsto (x : Domain d) : ∀ᶠ R : ℝ in atTop, scaled R x = 1 := by
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop ‖x‖] with R hR hx
  exact cutoff_scaled_one hR hx

theorem fderiv_scaled (R : ℝ) (x : Domain d) :
    fderiv ℝ (scaled R) x = R⁻¹ • fderiv ℝ cutoff (R⁻¹ • x) := by
  have h := (cutoff_smooth.differentiable (by simp) (R⁻¹ • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul R⁻¹)
  refine h.fderiv.trans ?_
  ext v
  simp

theorem scaled_derivative_bound (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ x : Domain d,
    ‖fderiv ℝ (scaled R) x‖ ≤ C * R⁻¹ := by
  have h₁ : HasCompactSupport (fderiv ℝ (cutoff : Domain d → ℝ)) := cutoff_compact.fderiv ℝ
  have h₂ : Continuous (fderiv ℝ (cutoff : Domain d → ℝ)) := cutoff_smooth.continuous_fderiv
    (by simp)
  obtain ⟨C,hC⟩ : ∃ C : ℝ, ∀ x : Domain d, ‖fderiv ℝ cutoff x‖ ≤ C :=
    h₁.exists_bound_of_continuous h₂
  refine ⟨C,(norm_nonneg _).trans (hC 0),fun R hR x => ?_⟩
  rw [fderiv_scaled,norm_smul,Real.norm_of_nonneg (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (hC _) (by positivity)

/-- Dominated convergence to zero for an `Lᵖ` seminorm with finite exponent. -/
theorem tendsto_eLpNorm_zero {ι X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G]
    {μ : Measure X} {l : Filter ι} [l.IsCountablyGenerated] {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ⊤)
    {u : ι → X → G} {b : X → ℝ} (hb : MemLp b p μ)
    (hu : ∀ᶠ i in l, AEStronglyMeasurable (u i) μ) (hub : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖u i x‖ ≤ b x)
    (h : ∀ᵐ x ∂μ, Tendsto (fun i => u i x) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (u i) p μ) l (𝓝 0) := by
  have hq := ENNReal.toReal_pos hp₀ hp
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp]
  have hf : ∫⁻ x, ‖b x‖ₑ ^ p.toReal ∂μ ≠ ⊤ :=
    (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp₀ hp hb.2).ne
  have ht : Tendsto (fun i => ∫⁻ x, ‖u i x‖ₑ ^ p.toReal ∂μ) l (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun x => ‖b x‖ₑ ^ p.toReal)
      (hu.mono fun i hi => hi.enorm.pow_const _) (hub.mono fun i hi => ?_) hf ?_
    · filter_upwards [hi] with x hx
      refine ENNReal.rpow_le_rpow (enorm_le_iff_norm_le.mpr ?_) hq.le
      exact hx.trans (le_abs_self _)
    · filter_upwards [h] with x hx
      have he := ((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto _).comp hx.enorm
      simpa [ENNReal.zero_rpow_of_pos hq,Function.comp_def] using he
  rw [lintegral_zero] at ht
  have he := ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp ht
  simpa [ENNReal.zero_rpow_of_pos (inv_pos.mpr hq),Function.comp_def] using he

section Limit

variable [NormedSpace ℝ E] {f : Domain d → E}

/-- Multiplication by the scaled cutoffs converges in every finite `Lᵖ`. -/
theorem scaled_smul_tendsto {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ⊤) (hf : MemLp f p) :
    Tendsto (fun R : ℝ => eLpNorm (fun x => scaled R x • f x - f x) p volume) atTop (𝓝 0) := by
  have hc (R : ℝ) := (scaled_smooth (d := d) R).continuous.aestronglyMeasurable (μ := volume)
  refine tendsto_eLpNorm_zero hp₀ hp hf.norm (.of_forall fun R => ((hc R).smul hf.1).sub hf.1)
    (.of_forall fun R => .of_forall fun x => ?_) (.of_forall fun x => ?_)
  · rw [show scaled R x • f x - f x = (scaled R x - 1) • f x by rw [sub_smul,one_smul],norm_smul]
    refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ?_)
    constructor <;> linarith [(scaled_range R x).1,(scaled_range R x).2]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [scaled_tendsto x] with R hR
    rw [hR,one_smul,sub_self]

/-- One mollification of a compactly supported function approximates finitely many weak
derivatives simultaneously, each in its own finite exponent. -/
theorem mollify_jets [CompleteSpace E] {ι : Type*} [Finite ι] (hk : HasCompactSupport f)
    {vs : ι → List (Domain d)} {g : ι → Domain d → E} {p : ι → ℝ≥0∞} (hp : ∀ i, 1 ≤ p i)
    (hpt : ∀ i, p i < ⊤) (hf : LocallyIntegrable f)
    (h : ∀ i, HasWeakDeriv volume ⊤ (vs i) f (g i)) (hg : ∀ i, MemLp (g i) (p i))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ u : Domain d → E, HasCompactSupport u ∧ ContDiff ℝ ∞ u ∧
      ∀ i, eLpNorm (directional (vs i) u - g i) (p i) volume < ε := by
  obtain ⟨ρ,-⟩ := exists_unit_mollifier (V := Domain d)
  have hr (n : ℕ) : 0 < 1 / ((n:ℝ)+1) := by positivity
  have hn : ∀ᶠ n : ℕ in atTop, ∀ i, eLpNorm (ρ.convolve (hr n) (g i) - g i) (p i) volume < ε :=
    eventually_all.mpr fun i => (ρ.tendsto_convolve (hp i) (hpt i) (hg i) hr
      tendsto_one_div_add_atTop_nhds_zero_nat).eventually (gt_mem_nhds hε)
  obtain ⟨n,hn⟩ := hn.exists
  refine ⟨ρ.convolve (hr n) f,ρ.compact_convolve (hr n) hk,ρ.contDiff_convolve (hr n) hf,
    fun i => ?_⟩
  rw [funext (ρ.weak_derivative_global (hr n) (h i))]
  exact hn i

end Limit

section H1

variable [NormedSpace ℝ E] {f : Domain d → E} {G : Domain d → Gradient d E}

/-- The truncations converge in `H¹`. -/
theorem truncate_tendsto (hf : MemLp f 2) (hG : MemLp G 2) (j : Fin d) :
    Tendsto (fun R : ℝ => eLpNorm (fun x => scaled R x • G x j +
      fderiv ℝ (scaled R) x (axis j) • f x - G x j) 2 volume) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := scaled_derivative_bound d
  have hj : MemLp (fun x => G x j) 2 := memLp_piLp_iff.mp hG j
  have h₁ := scaled_smul_tendsto two_ne_zero ENNReal.ofNat_ne_top hj
  have h₂ : Tendsto (fun R : ℝ => eLpNorm (fun x => fderiv ℝ (scaled R) x (axis j) • f x) 2
      volume) atTop (𝓝 0) := by
    have ht : Tendsto (fun R : ℝ => ENNReal.ofReal (C * R⁻¹) * eLpNorm f 2 volume) atTop (𝓝 0) := by
      have h := ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.const_mul C)
      simpa using ENNReal.Tendsto.mul_const h (.inr hf.2.ne)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) 2
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine ((fderiv ℝ (scaled R) x).le_opNorm _).trans ?_
    simpa [axis] using hb R hR x
  have ht := h₁.add h₂
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
    fun R => ?_
  have hs := scaled_smooth (d := d) R
  have hm : AEStronglyMeasurable (fun x => fderiv ℝ (scaled R) x (axis j) • f x) volume :=
    ((hs.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable.smul hf.1
  refine le_trans (le_of_eq ?_) (eLpNorm_add_le
    ((hs.continuous.aestronglyMeasurable.smul hj.1).sub hj.1) hm (by norm_num))
  exact congrArg (eLpNorm · 2 volume) (funext fun x => add_sub_right_comm _ _ _)

/-- Smooth compactly supported maps converging in `L²` together with all first derivatives. -/
theorem h1_approximation [CompleteSpace E] (h : HasWeakGradient ⊤ f G) (hf : MemLp f 2)
    (hG : MemLp G 2) :
    ∃ u : ℕ → Domain d → E, (∀ n, HasCompactSupport (u n)) ∧ (∀ n, ContDiff ℝ ∞ (u n)) ∧
      Tendsto (fun n => eLpNorm (u n - f) 2 volume) atTop (𝓝 0) ∧
      ∀ j, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (u n) x (axis j) - G x j) 2 volume)
        atTop (𝓝 0) := by
  let R := fun n : ℕ => (n:ℝ)+1
  have hR (n) : 0 < R n := by positivity
  have htR : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hε (n : ℕ) : 0 < ENNReal.ofReal (1 / R n) := ENNReal.ofReal_pos.mpr (one_div_pos.mpr (hR n))
  have htε : Tendsto (fun n => ENNReal.ofReal (1 / R n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using!
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  let w := fun n x => scaled (R n) x • f x
  let D := fun n j x => scaled (R n) x • G x j + fderiv ℝ (scaled (R n)) x (axis j) • f x
  have hs (n) := scaled_smooth (d := d) (R n)
  have hc (n) := scaled_compact (d := d) (hR n)
  have hG' (j) : MemLp (fun x => G x j) 2 := memLp_piLp_iff.mp hG j
  have hb {η : Domain d → ℝ} (hη : Continuous η) (hk : HasCompactSupport η) {u : Domain d → E}
      (hu : MemLp u 2) : MemLp (fun x => η x • u x) 2 := by
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hη
    exact hu.of_le_mul (hη.aestronglyMeasurable.smul hu.1) (.of_forall fun x => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  have hw (n) : MemLp (w n) 2 := hb (hs n).continuous (hc n) hf
  have hD (n j) : MemLp (D n j) 2 := (hb (hs n).continuous (hc n) (hG' j)).add
    (hb (((hs n).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hc n).fderiv_apply ℝ (axis j)) hf)
  have hd (n j) : HasWeakDeriv volume ⊤ [axis j] (w n) (D n j) :=
    (h.2 j).mul_cutoff (hs n).contDiffOn
  have hl (n) : LocallyIntegrable (w n) := (hw n).locallyIntegrable (by norm_num)
  have hu (n) := mollify_jets (ι := Option (Fin d)) (f := w n) (hc n).smul_right
    (vs := fun i => i.elim [] fun j => [axis j]) (g := fun i => i.elim (w n) (D n))
    (p := fun _ => 2) (fun _ => by norm_num) (fun _ => by norm_num) (hl n)
    (fun i => by
      cases i with
      | none => exact HasWeakDeriv.refl ((hl n).locallyIntegrableOn _)
      | some j => exact hd n j)
    (fun i => by
      cases i with
      | none => exact hw n
      | some j => exact hD n j) (hε n)
  choose u hk hu hv using hu
  have hz {a : ℕ → ℝ≥0∞} {b : ℕ → ℝ≥0∞} (hb : Tendsto b atTop (𝓝 0))
      (hab : ∀ n, a n ≤ ENNReal.ofReal (1 / R n) + b n) : Tendsto a atTop (𝓝 0) := by
    have ht := htε.add hb
    rw [add_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) hab
  refine ⟨u,hk,hu,?_,fun j => ?_⟩
  · refine hz ((scaled_smul_tendsto two_ne_zero ENNReal.ofNat_ne_top hf).comp htR) fun n => ?_
    have hm := (hu n).continuous.aestronglyMeasurable (μ := volume)
    have h₁ := eLpNorm_add_le (hm.sub (hw n).1) ((hw n).1.sub hf.1) (by norm_num : 1 ≤ (2:ℝ≥0∞))
    rw [sub_add_sub_cancel] at h₁
    exact h₁.trans (add_le_add_left (hv n none).le _)
  · refine hz ((truncate_tendsto hf hG j).comp htR) fun n => ?_
    have hm := (((hu n).continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := axis j))).aestronglyMeasurable (μ := volume)
    have h₁ := eLpNorm_add_le (hm.sub (hD n j).1) ((hD n j).1.sub (hG' j).1)
      (by norm_num : 1 ≤ (2:ℝ≥0∞))
    rw [sub_add_sub_cancel] at h₁
    exact h₁.trans (add_le_add_left (hv n (some j)).le _)

/-- Every map with square integrable weak gradient is a limit of compact smooth maps in the full
`H¹` norm. -/
theorem h1_density [CompleteSpace E] (h : HasWeakGradient ⊤ f G) (hf : MemLp f 2)
    (hG : MemLp G 2) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ u : Domain d → E, HasCompactSupport u ∧ ContDiff ℝ ∞ u ∧
      (eLpNorm (u - f) 2 volume ^ 2 +
        ∑ j, eLpNorm (fun x => fderiv ℝ u x (axis j) - G x j) 2 volume ^ 2) ^ (1/2 : ℝ) < ε := by
  obtain ⟨u,hk,hu,h₀,h₁⟩ := h1_approximation h hf hG
  have hq {a : ℕ → ℝ≥0∞} (ha : Tendsto a atTop (𝓝 0)) : Tendsto (fun n => a n ^ 2) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((ENNReal.continuous_pow 2).tendsto 0).comp ha
  have ht := (hq h₀).add (tendsto_finsetSum Finset.univ fun j _ => hq (h₁ j))
  simp only [Finset.sum_const_zero,add_zero] at ht
  have he := ((ENNReal.continuous_rpow_const (y := 1/2)).tendsto 0).comp ht
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at he
  obtain ⟨n,hn⟩ := (he.eventually (gt_mem_nhds hε)).exists
  exact ⟨u n,hk n,hu n,hn⟩

end H1

end Curvature.Restart.Completed.Background
