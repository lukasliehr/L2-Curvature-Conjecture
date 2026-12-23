import Curvature.Extension.Ball.Density.Approximation
import Curvature.Restart.Completed.Background.Density
import Curvature.Sobolev.ThreeApproximation

/-!
# Compact smooth approximation of first and second derivatives

For step 3 of `st:restart:completed-wave:spaces`. A function in `L⁶` with square integrable first
and second derivatives is truncated by the cutoffs `χ_R`. The first derivative of the cutoff is
paired with the `L⁶` tail on the annulus. The second derivative has `L³` norm `C/R` by scaling.
One mollification then approximates all derivatives of both orders in `L²`.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Restart.Completed

open Sobolev
open Background (scaled_smul_tendsto mollify_jets scaled_derivative_bound)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Domain 3 → E}
    {G : Domain 3 → Gradient 3 E} {H : Domain 3 → Gradient 3 (Gradient 3 E)}

section Scaling

/-- The `L³` norm of a dilated function. -/
theorem dilated_three {θ : Domain 3 → ℝ} (hθ : Continuous θ) {R : ℝ} (hR : 0 < R) :
    eLpNorm (fun x => θ (R⁻¹ • x)) 3 volume = ENNReal.ofReal R * eLpNorm θ 3 volume := by
  have hm : Measurable fun x : Domain 3 => R⁻¹ • x := by fun_prop
  have h := eLpNorm_map_measure (p := 3) (hθ.aestronglyMeasurable (μ := Measure.map
    (fun x : Domain 3 => R⁻¹ • x) volume)) hm.aemeasurable
  rw [Measure.map_addHaar_smul volume (inv_ne_zero hR.ne'),
    eLpNorm_smul_measure_of_ne_top (by norm_num)] at h
  change eLpNorm (θ ∘ fun x => R⁻¹ • x) 3 volume = _
  rw [← h,smul_eq_mul]
  congr 1
  have he : |((R⁻¹ ^ finrank ℝ (Domain 3))⁻¹)| = R ^ (3:ℕ) := by
    rw [finrank_euclideanSpace_fin,inv_pow,inv_inv,abs_of_pos (pow_pos hR 3)]
  rw [he,ENNReal.ofReal_pow hR.le]
  have h3 : (1 / (3:ℝ≥0∞)).toReal = ((3:ℕ):ℝ)⁻¹ := by norm_num
  rw [h3,ENNReal.pow_rpow_inv_natCast (by norm_num)]

/-- The second derivatives of the scaled cutoff. -/
theorem cutoffR_second (R : ℝ) (i j : Fin 3) (x : Domain 3) :
    fderiv ℝ (fun y => fderiv ℝ (cutoffR R) y (axis j)) x (axis i) =
      R⁻¹ ^ 2 *
        fderiv ℝ (fun y => fderiv ℝ (cutoff : Domain 3 → ℝ) y (axis j)) (R⁻¹ • x) (axis i) := by
  have h₁ : (fun y => fderiv ℝ (cutoffR R) y (axis j)) = fun y =>
      R⁻¹ * fderiv ℝ (cutoff : Domain 3 → ℝ) (R⁻¹ • y) (axis j) := by
    funext y
    rw [show fderiv ℝ (cutoffR R) y = R⁻¹ • fderiv ℝ cutoff (R⁻¹ • y) from
      Background.fderiv_scaled R y,smul_apply,smul_eq_mul]
  have hs : ContDiff ℝ ∞ fun y => fderiv ℝ (cutoff : Domain 3 → ℝ) y (axis j) :=
    (cutoff_smooth.fderiv_right (by simp)).clm_apply contDiff_const
  have h₂ := ((hs.differentiable (by simp) (R⁻¹ • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul R⁻¹)).const_mul R⁻¹
  rw [h₁]
  refine (congrArg (fun L : Domain 3 →L[ℝ] ℝ => L (axis i)) h₂.fderiv).trans ?_
  simp [sq,mul_assoc]

/-- The term with two derivatives on the cutoff tends to zero in `L²`. -/
theorem second_error_tendsto (hf : MemLp f 6) (i j : Fin 3) :
    Tendsto (fun R : ℝ => eLpNorm (fun x =>
      fderiv ℝ (fun y => fderiv ℝ (cutoffR R) y (axis j)) x (axis i) • f x) 2 volume)
      atTop (𝓝 0) := by
  haveI : ENNReal.HolderTriple 3 6 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  let θ := fun y => fderiv ℝ (fun y => fderiv ℝ (cutoff : Domain 3 → ℝ) y (axis j)) y (axis i)
  have hs : ContDiff ℝ ∞ fun y => fderiv ℝ (cutoff : Domain 3 → ℝ) y (axis j) :=
    (cutoff_smooth.fderiv_right (by simp)).clm_apply contDiff_const
  have hθ : Continuous θ := (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hk : HasCompactSupport θ :=
    (cutoff_compact.fderiv_apply ℝ (axis j)).fderiv_apply ℝ (axis i)
  have hm : MemLp θ 3 volume := hθ.memLp_of_hasCompactSupport hk
  have ht : Tendsto (fun R : ℝ => ENNReal.ofReal R⁻¹ * (eLpNorm θ 3 volume * eLpNorm f 6 volume))
      atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal tendsto_inv_atTop_zero
    simpa using ENNReal.Tendsto.mul_const h (.inr (ENNReal.mul_ne_top hm.2.ne hf.2.ne))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hd : Continuous fun x => θ (R⁻¹ • x) := hθ.comp (by fun_prop)
  have h₁ : eLpNorm (fun x => θ (R⁻¹ • x) • f x) 2 volume ≤
      eLpNorm (fun x => θ (R⁻¹ • x)) 3 volume * eLpNorm f 6 volume :=
    eLpNorm_smul_le_mul_eLpNorm (p := 3) (q := 6) hf.1 hd.aestronglyMeasurable
  have h₂ : (fun x => fderiv ℝ (fun y => fderiv ℝ (cutoffR R) y (axis j)) x (axis i) • f x) =
      R⁻¹ ^ 2 • fun x => θ (R⁻¹ • x) • f x := by
    funext x
    rw [cutoffR_second,mul_smul]
    rfl
  rw [h₂,eLpNorm_const_smul]
  refine (mul_le_mul_right h₁ _).trans (le_of_eq ?_)
  rw [dilated_three hθ hR,← mul_assoc,← mul_assoc,← mul_assoc]
  congr 2
  rw [Real.enorm_of_nonneg (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end Scaling

/-- The term with one derivative on the cutoff tends to zero in `L²`. -/
theorem first_error_tendsto {u : Domain 3 → E} (hu : MemLp u 2) (i : Fin 3) :
    Tendsto (fun R : ℝ => eLpNorm (fun x => fderiv ℝ (cutoffR R) x (axis i) • u x) 2 volume)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := scaled_derivative_bound 3
  have ht : Tendsto (fun R : ℝ => ENNReal.ofReal (C * R⁻¹) * eLpNorm u 2 volume) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.const_mul C)
    simpa using ENNReal.Tendsto.mul_const h (.inr hu.2.ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) 2
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine ((fderiv ℝ (cutoffR R) x).le_opNorm _).trans ?_
  have h := hb R hR x
  rw [norm_axis,mul_one]
  exact h

/-- The term with one derivative on the cutoff and the function itself. -/
theorem value_error_tendsto (hf : MemLp f 6) (j : Fin 3) :
    Tendsto (fun R : ℝ => eLpNorm (fun x => fderiv ℝ (cutoffR R) x (axis j) • f x) 2 volume)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (cutoffError_tendsto hf)
    (fun _ => zero_le) fun R => eLpNorm_mono fun x => ?_
  exact PiLp.norm_apply_le (cutoffError R f x) j

/-- Compact smooth functions approximate all derivatives of the first two orders in `L²`. -/
theorem second_approximation [CompleteSpace E] (hf : MemLp f 6)
    (h : ∀ j, HasWeakDeriv volume ⊤ [axis j] f fun x => G x j)
    (h' : ∀ i j, HasWeakDeriv volume ⊤ [axis i] (fun x => G x j) fun x => H x i j)
    (hG : MemLp G 2) (hH : MemLp H 2) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ u : Domain 3 → E, HasCompactSupport u ∧ ContDiff ℝ ∞ u ∧
      (∀ j, eLpNorm (fun x => fderiv ℝ u x (axis j) - G x j) 2 volume < ε) ∧
      ∀ i j, eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ u y (axis j)) x (axis i) - H x i j) 2
        volume < ε := by
  have hg (j) : MemLp (fun x => G x j) 2 := memLp_piLp_iff.mp hG j
  have hh (i j) : MemLp (fun x => H x i j) 2 := memLp_piLp_iff.mp (memLp_piLp_iff.mp hH i) j
  let D := fun (R : ℝ) (j : Fin 3) x => cutoffR R x • G x j + fderiv ℝ (cutoffR R) x (axis j) • f x
  let T := fun (R : ℝ) (i j : Fin 3) x =>
    (cutoffR R x • H x i j + fderiv ℝ (cutoffR R) x (axis i) • G x j) +
      (fderiv ℝ (cutoffR R) x (axis j) • G x i +
        fderiv ℝ (fun y => fderiv ℝ (cutoffR R) y (axis j)) x (axis i) • f x)
  have hs (R : ℝ) := cutoffR_smooth R
  have hs' (R : ℝ) (j : Fin 3) : ContDiff ℝ ∞ fun y => fderiv ℝ (cutoffR R) y (axis j) :=
    ((hs R).fderiv_right (by simp)).clm_apply contDiff_const
  have hc₂ (R : ℝ) (i j : Fin 3) :
      Continuous fun x => fderiv ℝ (fun y => fderiv ℝ (cutoffR R) y (axis j)) x (axis i) :=
    ((hs' R j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hsub {a b : Domain 3 → E} (ha : AEStronglyMeasurable a volume)
      (hb : AEStronglyMeasurable b volume) : AEStronglyMeasurable (fun x => a x + b x) volume :=
    ha.add hb
  have tD (j) : Tendsto (fun R => eLpNorm (fun x => D R j x - G x j) 2 volume) atTop (𝓝 0) := by
    have ht := (scaled_smul_tendsto two_ne_zero ENNReal.ofNat_ne_top (hg j)).add
      (value_error_tendsto hf j)
    rw [add_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
      fun R => ?_
    refine le_trans (le_of_eq ?_) (eLpNorm_add_le
      (((hs R).continuous.aestronglyMeasurable.smul (hg j).1).sub (hg j).1)
      ((hs' R j).continuous.aestronglyMeasurable.smul hf.1) (by norm_num))
    exact congrArg (eLpNorm · 2 volume) (funext fun x => add_sub_right_comm _ _ _)
  have tT (i j) : Tendsto (fun R => eLpNorm (fun x => T R i j x - H x i j) 2 volume)
      atTop (𝓝 0) := by
    have ht := ((scaled_smul_tendsto two_ne_zero ENNReal.ofNat_ne_top (hh i j)).add
      (first_error_tendsto (hg j) i)).add ((first_error_tendsto (hg i) j).add
        (second_error_tendsto hf i j))
    simp only [add_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
      fun R => ?_
    have m₁ := ((hs R).continuous.aestronglyMeasurable (μ := volume)).smul (hh i j).1
    have m₂ := ((hs' R i).continuous.aestronglyMeasurable (μ := volume)).smul (hg j).1
    have m₃ := ((hs' R j).continuous.aestronglyMeasurable (μ := volume)).smul (hg i).1
    have m₄ := ((hc₂ R i j).aestronglyMeasurable (μ := volume)).smul hf.1
    have e₁ := eLpNorm_add_le (m₁.sub (hh i j).1) m₂ (by norm_num : 1 ≤ (2:ℝ≥0∞))
    have e₂ := eLpNorm_add_le m₃ m₄ (by norm_num : 1 ≤ (2:ℝ≥0∞))
    have e₃ := eLpNorm_add_le ((m₁.sub (hh i j).1).add m₂) (m₃.add m₄)
      (by norm_num : 1 ≤ (2:ℝ≥0∞))
    refine le_trans (le_of_eq (congrArg (eLpNorm · 2 volume) (funext fun x => ?_)))
      (e₃.trans (add_le_add e₁ e₂))
    change T R i j x - H x i j = (cutoffR R x • H x i j - H x i j +
      fderiv ℝ (cutoffR R) x (axis i) • G x j) + (fderiv ℝ (cutoffR R) x (axis j) • G x i +
        fderiv ℝ (fun y => fderiv ℝ (cutoffR R) y (axis j)) x (axis i) • f x)
    simp only [T]
    abel
  have hε' : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨R,hR,hD,hT⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_all.mpr fun j => (tD j).eventually (gt_mem_nhds hε')).and
      (eventually_all.mpr fun i => eventually_all.mpr fun j =>
        (tT i j).eventually (gt_mem_nhds hε')))).exists
  have hk := cutoffR_compact hR
  have hk' (j : Fin 3) := hk.fderiv_apply ℝ (axis j)
  have hb {a : Domain 3 → ℝ} (ha : Continuous a) (hk : HasCompactSupport a) {u : Domain 3 → E}
      (hu : MemLp u 2) : MemLp (fun x => a x • u x) 2 := by
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous ha
    exact hu.of_le_mul (ha.aestronglyMeasurable.smul hu.1) (.of_forall fun x => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  have hf₂ {a : Domain 3 → ℝ} (ha : Continuous a) (hk : HasCompactSupport a) :
      MemLp (fun x => a x • f x) 2 := memLp_compact_mul (.inl hf) ha hk
  have mD (j) : MemLp (D R j) 2 := (hb (hs R).continuous hk (hg j)).add
    (hf₂ (hs' R j).continuous (hk' j))
  have mT (i j) : MemLp (T R i j) 2 := ((hb (hs R).continuous hk (hh i j)).add
    (hb (hs' R i).continuous (hk' i) (hg j))).add ((hb (hs' R j).continuous (hk' j) (hg i)).add
      (hf₂ (hc₂ R i j) ((hk' j).fderiv_apply ℝ (axis i))))
  have wD (j) : HasWeakDeriv volume ⊤ [axis j] (fun x => cutoffR R x • f x) (D R j) :=
    (h j).mul_cutoff (hs R).contDiffOn
  have wT (i j) : HasWeakDeriv volume ⊤ [axis i] (D R j) (T R i j) :=
    ((h' i j).mul_cutoff (hs R).contDiffOn).add ((h i).mul_cutoff (hs' R j).contDiffOn)
  have hw : MemLp (fun x => cutoffR R x • f x) 2 := hf₂ (hs R).continuous hk
  obtain ⟨u,hu,hu',hv⟩ := mollify_jets (ι := Fin 3 ⊕ Fin 3 × Fin 3)
    (f := fun x => cutoffR R x • f x) hk.smul_right
    (vs := Sum.elim (fun j => [axis j]) fun z => [axis z.1,axis z.2])
    (g := Sum.elim (D R) fun z => T R z.1 z.2) (p := fun _ => 2) (fun _ => by norm_num)
    (fun _ => by norm_num) (hw.locallyIntegrable (by norm_num))
    (fun i => by
      rcases i with j | ⟨i,j⟩
      · exact wD j
      · exact ((wD j).append (wT i j)).perm (List.Perm.swap _ _ _))
    (fun i => by
      rcases i with j | ⟨i,j⟩
      · exact mD j
      · exact mT i j) hε'
  have hd (v : Domain 3) : ContDiff ℝ ∞ (directional [v] u) :=
    (hu'.fderiv_right (by simp)).clm_apply contDiff_const
  have hd₂ (v w : Domain 3) : Continuous (directional [v,w] u) :=
    ((hd w).continuous_fderiv (by simp)).clm_apply continuous_const
  have hsum {a b c : Domain 3 → E} (ha : AEStronglyMeasurable a volume) (hb : MemLp b 2)
      (hc : MemLp c 2) (h₁ : eLpNorm (a - b) 2 volume < ε / 2)
      (h₂ : eLpNorm (fun x => b x - c x) 2 volume < ε / 2) :
      eLpNorm (fun x => a x - c x) 2 volume < ε := by
    have h₃ := eLpNorm_add_le (ha.sub hb.1) (hb.1.sub hc.1) (by norm_num : 1 ≤ (2:ℝ≥0∞))
    rw [sub_add_sub_cancel] at h₃
    exact h₃.trans_lt ((ENNReal.add_lt_add h₁ h₂).trans_eq (ENNReal.add_halves ε))
  exact ⟨u,hu,hu',fun j => hsum (hd (axis j)).continuous.aestronglyMeasurable (mD j) (hg j)
      (hv (.inl j)) (hD j),
    fun i j => hsum (hd₂ (axis i) (axis j)).aestronglyMeasurable (mT i j) (hh i j) (hv (.inr (i,j)))
      (hT i j)⟩

end Curvature.Restart.Completed
