import Curvature.Sobolev.Homogeneous
import Curvature.Sobolev.Three

/-!
# Simultaneous Euclidean approximation

Lemma `st:fm038-1:density`. One cutoff radius and one smoothing scale serve all exponents
of a finite set. The gradient error consists of the tail of the gradient and the product
of the function with a cutoff gradient of size at most a constant over the radius.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Sobolev.Approximation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : Domain 3 → E} {G : Domain 3 → Gradient 3 E}

theorem truncation_memLp {p : ℝ≥0∞} (hu : MemLp u p) {R : ℝ} (hR : 0 < R) :
    MemLp (cutoffR R • u) p :=
  hu.smul ((cutoffR_smooth R).continuous.memLp_of_hasCompactSupport (cutoffR_compact hR) (p := ⊤))

theorem cutoffError_le {R : ℝ} (hR : 0 < R) (u : Domain 3 → E) (p : ℝ≥0∞) :
    eLpNorm (cutoffError R u) p volume ≤
      ENNReal.ofReal (R⁻¹ * cutoffGradientBound) * eLpNorm u p volume := by
  have hb : 0 ≤ R⁻¹ * cutoffGradientBound :=
    mul_nonneg (inv_nonneg.mpr hR.le) cutoffGradientBound_nonneg
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) p
  rw [norm_cutoffError]
  exact mul_le_mul_of_nonneg_right (cutoffR_gradient_bound hR x) (norm_nonneg _)

theorem cutoffError_measurable {R : ℝ} (hu : AEStronglyMeasurable u) :
    AEStronglyMeasurable (cutoffError R u) := by
  have hc : Continuous (classicalGradient (cutoffR R)) :=
    classicalGradient_continuous ((cutoffR_smooth R).of_le (by simp))
  have h : Continuous fun z : Gradient 3 ℝ × E => (WithLp.toLp 2 fun j => z.1 j • z.2 :
      Gradient 3 E) :=
    (PiLp.continuous_toLp 2 fun _ : Fin 3 => E).comp (continuous_pi fun j =>
      ((PiLp.continuous_apply 2 _ j).comp continuous_fst).smul continuous_snd)
  exact h.comp_aestronglyMeasurable (hc.aestronglyMeasurable.prodMk hu)

theorem truncGradient_mem {p : ℝ≥0∞} {R : ℝ} (hR : 0 < R) (hu : MemLp u p)
    (hG : MemLp G p) : MemLp (truncGradient R u G) p :=
  (truncation_memLp hG hR).add ⟨cutoffError_measurable hu.1,(cutoffError_le hR u p).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2)⟩

/-- The cutoff error of the gradient tends to zero at every finite exponent. -/
theorem truncGradient_limit {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) (hu : MemLp u p)
    (hG : MemLp G p) :
    Tendsto (fun R => eLpNorm (truncGradient R u G - G) p volume) atTop (𝓝 0) := by
  have h₁ := cutoffR_smul_tendsto (zero_lt_one.trans_le hp).ne' hpt hG
  have h₂ : Tendsto (fun R : ℝ => ENNReal.ofReal (R⁻¹ * cutoffGradientBound) *
      eLpNorm u p volume) atTop (𝓝 0) := by
    have hh := ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.mul_const cutoffGradientBound)
    rw [zero_mul,ENNReal.ofReal_zero] at hh
    have hk := ENNReal.Tendsto.mul_const hh (Or.inr hu.2.ne)
    rwa [zero_mul] at hk
  have h := h₁.add h₂
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hc := (cutoffR_smooth R).continuous.aestronglyMeasurable.smul hG.1
  rw [truncGradient,add_sub_right_comm]
  exact (eLpNorm_add_le (hc.sub hG.1) (cutoffError_measurable hu.1) hp).trans
    (add_le_add_right (cutoffError_le hR u p) _)

variable [FiniteDimensional ℝ E]

/-- One smoothing scale gives small errors for every exponent. -/
theorem smoothing {P Q : Finset ℝ≥0∞} (hne : P.Nonempty) (hP : ∀ p ∈ P, 1 ≤ p ∧ p ≠ ⊤)
    (hQ : Q ⊆ P) (hu : ∀ p ∈ P, MemLp u p) (hk : HasCompactSupport u)
    (hw : Q.Nonempty → HasWeakGradient ⊤ u G) (hG : ∀ p ∈ Q, MemLp G p) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ v : Domain 3 → E, HasCompactSupport v ∧ ContDiff ℝ ∞ v ∧
      (∀ p ∈ P, eLpNorm (v - u) p volume < ε) ∧
      ∀ p ∈ Q, eLpNorm (classicalGradient v - G) p volume < ε := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨ρ,-⟩ := exists_unit_mollifier (V := Domain 3)
  have hr (n : ℕ) : 0 < 1 / ((n:ℝ) + 1) := by positivity
  have hl := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have ha : ∀ᶠ n in atTop, ∀ p ∈ P, eLpNorm (ρ.convolve (hr n) u - u) p volume < ε :=
    P.eventually_all.mpr fun p hp => (ρ.tendsto_convolve (hP p hp).1 (hP p hp).2.lt_top
      (hu p hp) hr hl).eventually (gt_mem_nhds hε)
  have hb : ∀ᶠ n in atTop, ∀ p ∈ Q, eLpNorm (ρ.convolve (hr n) G - G) p volume < ε :=
    Q.eventually_all.mpr fun p hp => (ρ.tendsto_convolve (hP p (hQ hp)).1
      (hP p (hQ hp)).2.lt_top (hG p hp) hr hl).eventually (gt_mem_nhds hε)
  obtain ⟨n,hn,hn'⟩ := (ha.and hb).exists
  obtain ⟨q,hq⟩ := hne
  refine ⟨ρ.convolve (hr n) u,ρ.compact_convolve (hr n) hk,
    ρ.contDiff_convolve (hr n) ((hu q hq).locallyIntegrable (hP q hq).1),hn,fun p hp => ?_⟩
  have he : classicalGradient (ρ.convolve (hr n) u) = ρ.convolve (hr n) G :=
    ρ.gradient_convolve (hr n) (hw ⟨p,hp⟩) ((hG p hp).locallyIntegrable (hP p (hQ hp)).1)
  rw [he]
  exact hn' p hp

/-- One sequence of tests converges in every norm of the finite set `P`, and its gradients
converge in every norm of the subset `Q`. For empty `Q` no weak gradient is required. -/
theorem simultaneous {P Q : Finset ℝ≥0∞} (hne : P.Nonempty) (hP : ∀ p ∈ P, 1 ≤ p ∧ p ≠ ⊤)
    (hQ : Q ⊆ P) (hu : ∀ p ∈ P, MemLp u p) (hw : Q.Nonempty → HasWeakGradient ⊤ u G)
    (hG : ∀ p ∈ Q, MemLp G p) :
    ∃ v : ℕ → Domain 3 → E, (∀ m, HasCompactSupport (v m)) ∧ (∀ m, ContDiff ℝ ∞ (v m)) ∧
      (∀ p ∈ P, Tendsto (fun m => eLpNorm (v m - u) p volume) atTop (𝓝 0)) ∧
      ∀ p ∈ Q, Tendsto (fun m => eLpNorm (classicalGradient (v m) - G) p volume)
        atTop (𝓝 0) := by
  let R := fun n : ℕ => (n:ℝ) + 1
  let ε := fun n => ENNReal.ofReal (1 / R n)
  have hR (n) : 0 < R n := by unfold R; positivity
  have htR : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hε (n) : 0 < ε n := ENNReal.ofReal_pos.mpr (one_div_pos.mpr (hR n))
  have htε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using!
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hs (n) := smoothing hne hP hQ (fun p hp => truncation_memLp (hu p hp) (hR n))
    (cutoffR_compact (hR n)).smul_right (fun h => hasWeakGradient_truncation (hw h) (R n))
    (fun p hp => truncGradient_mem (hR n) (hu p (hQ hp)) (hG p hp)) (hε n)
  choose v hk hc hv hv' using hs
  refine ⟨v,hk,hc,fun p hp => ?_,fun p hp => ?_⟩
  · have ht := htε.add
      ((cutoffR_smul_tendsto (zero_lt_one.trans_le (hP p hp).1).ne' (hP p hp).2 (hu p hp)).comp htR)
    rw [zero_add] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
      fun n => ?_
    have hm := truncation_memLp (hu p hp) (hR n)
    have he := eLpNorm_add_le (((hc n).continuous.aestronglyMeasurable (μ := volume)).sub hm.1)
      (hm.1.sub (hu p hp).1) (hP p hp).1
    rw [sub_add_sub_cancel] at he
    exact he.trans (add_le_add_left (hv n p hp).le _)
  · have hp' := hP p (hQ hp)
    have ht := htε.add ((truncGradient_limit hp'.1 hp'.2 (hu p (hQ hp)) (hG p hp)).comp htR)
    rw [zero_add] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
      fun n => ?_
    have hm := truncGradient_mem (hR n) (hu p (hQ hp)) (hG p hp)
    have he := eLpNorm_add_le (((classicalGradient_continuous
      ((hc n).of_le (by simp))).aestronglyMeasurable (μ := volume)).sub hm.1)
      (hm.1.sub (hG p hp).1) hp'.1
    rw [sub_add_sub_cancel] at he
    exact he.trans (add_le_add_left (hv' n p hp).le _)

/-- The final assertion, with the constant `S₃ = 4/√3` of the test-function inequality. -/
theorem sobolev_two (hu : MemLp u 2) (hw : HasWeakGradient ⊤ u G)
    (hG : MemLp G 2) :
    MemLp u 6 ∧ eLpNorm u 6 volume ≤ ENNReal.ofReal S₃ * eLpNorm G 2 volume :=
  sobolev_three hw hG (Or.inr (memLp_radialQuotient hu))

end Curvature.Sobolev.Approximation
