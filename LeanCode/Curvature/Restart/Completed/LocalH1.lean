import Curvature.Measure.Mollifier.Convergence
import Curvature.Sobolev.LocalSmoothness.Cutoff
import Curvature.Sobolev.WeakClosure
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Local H¹ functions with a specified weak derivative

For `st:fm160-1:weak-calculus`. A function is in `H¹_loc` of an open set when it and its weak
derivative are square integrable on compact subsets. On each compact subset it is a limit of
smooth functions together with the first derivatives, in `L²` and almost everywhere. A weak
equation on the interiors of the compact subsets holds on the whole open set, so tests need
no partition of unity.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Restart.Completed

open Sobolev

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Opens (Domain d)} {f g : Domain d → E} {A : Domain d → Domain d →L[ℝ] E}
    {K : Set (Domain d)}

/-- `f ∈ H¹_loc(O)`, with the weak derivative `A`. -/
structure LocalH1 (O : Opens (Domain d)) (f : Domain d → E) (A : Domain d → Domain d →L[ℝ] E) :
    Prop where
  value : LocalSquare O f
  first : LocalSquare O A
  weak : ∀ i, HasWeakDeriv volume O [axis i] f fun x => A x (axis i)

omit [NormedSpace ℝ E] in
theorem localSquare_mono (h : LocalSquare O f) {V : Opens (Domain d)} (hV : V ≤ O) :
    LocalSquare V f := fun K hK => h K (hK.trans hV)

omit [NormedSpace ℝ E] in
theorem localSquare_locallyIntegrable (h : LocalSquare O f) : LocallyIntegrableOn f O volume := by
  refine (locallyIntegrableOn_iff O.isOpen.isLocallyClosed).mpr fun K hK hk => ?_
  haveI : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hk.measure_lt_top⟩
  exact (h K hK hk).integrable (by norm_num)

omit [NormedSpace ℝ E] in
theorem localSquare_continuous (hf : ContinuousOn f O) : LocalSquare O f := fun _ hK hk =>
  (memLp_two_iff_integrable_sq_norm ((hf.mono hK).aestronglyMeasurable hk.measurableSet)).mpr
    (((hf.mono hK).norm.pow 2).integrableOn_compact hk)

/-- A weak equation may be checked on the interiors of the compact subsets. -/
theorem weakDeriv_of_interior {vs : List (Domain d)}
    (h : ∀ K ⊆ (O : Set (Domain d)), IsCompact K →
      HasWeakDeriv volume ⟨interior K,isOpen_interior⟩ vs f g) : HasWeakDeriv volume O vs f g := by
  have hb {K' : Set (Domain d)} (hK : K' ⊆ O) (hk : IsCompact K') :
      ∃ L ⊆ (O : Set (Domain d)), IsCompact L ∧ K' ⊆ interior L := by
    obtain ⟨L,hL,hKL,hLO⟩ := exists_compact_between hk O.isOpen hK
    exact ⟨L,hLO,hL,hKL⟩
  refine ⟨?_,?_,fun φ => ?_⟩
  · refine (locallyIntegrableOn_iff O.isOpen.isLocallyClosed).mpr fun K hK hk => ?_
    obtain ⟨L,hL,hc,hKL⟩ := hb hK hk
    exact (h L hL hc).source.integrableOn_compact_subset hKL hk
  · refine (locallyIntegrableOn_iff O.isOpen.isLocallyClosed).mpr fun K hK hk => ?_
    obtain ⟨L,hL,hc,hKL⟩ := hb hK hk
    exact (h L hL hc).target.integrableOn_compact_subset hKL hk
  · obtain ⟨L,hL,hc,hKL⟩ := hb φ.tsupport_subset φ.hasCompactSupport
    let ψ : 𝓓((⟨interior L,isOpen_interior⟩ : Opens (Domain d)), ℝ) :=
      ⟨φ,φ.contDiff,φ.hasCompactSupport,hKL⟩
    have he (ws : List (Domain d)) : (⇑(testD ws ψ) : Domain d → ℝ) = testD ws φ := by
      induction ws with
      | nil => rfl
      | cons w ws ih =>
        funext x
        rw [testD_cons,testD_cons,ih]
    have hh := (h L hL hc).equation ψ
    rw [he] at hh
    exact hh

theorem LocalH1.restrict (h : LocalH1 O f A) {V : Opens (Domain d)} (hV : V ≤ O) :
    LocalH1 V f A :=
  ⟨localSquare_mono h.value hV,localSquare_mono h.first hV,
    fun i => HasWeakDeriv.restrict (h.weak i) hV⟩

theorem LocalH1.congr (h : LocalH1 O f A) {A' : Domain d → Domain d →L[ℝ] E}
    (hf : f =ᵐ[volume.restrict O] g) (hA : A =ᵐ[volume.restrict O] A') : LocalH1 O g A' := by
  refine ⟨fun K hK hk => (h.value K hK hk).ae_eq (hf.filter_mono (ae_mono
    (Measure.restrict_mono hK le_rfl))),fun K hK hk => (h.first K hK hk).ae_eq (hA.filter_mono
      (ae_mono (Measure.restrict_mono hK le_rfl))),fun i => (h.weak i).congr hf ?_⟩
  filter_upwards [hA] with x hx
  rw [hx]

/-- The weak derivative is unique as a class on the open set. -/
theorem LocalH1.unique [CompleteSpace E] (h : LocalH1 O f A) {A' : Domain d → Domain d →L[ℝ] E}
    (h' : LocalH1 O f A') : A =ᵐ[volume.restrict O] A' := by
  filter_upwards [ae_all_iff.mpr fun i => (h.weak i).unique (h'.weak i)] with x hx
  ext v
  rw [← (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.sum_repr v]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  have ha : (EuclideanSpace.basisFun (Fin d) ℝ).toBasis i = axis i := by simp [axis]
  rw [ha]
  exact hx i

/-- Functions which are once continuously differentiable on the open set. -/
theorem LocalH1.classical (hf : ContDiffOn ℝ 1 f O) : LocalH1 O f (fderiv ℝ f) := by
  exact ⟨localSquare_continuous hf.continuousOn,
    localSquare_continuous (hf.continuousOn_fderiv_of_isOpen O.isOpen le_rfl),
    fun i => hasWeakDeriv_of_contDiffOn hf (axis i)⟩

/-- Convergence in `L²` of a set of finite measure implies convergence in `L¹`. -/
theorem tendsto_one_of_two {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G]
    {μ : Measure X} [IsFiniteMeasure μ] {u : ℕ → X → G}
    (hm : ∀ n, AEStronglyMeasurable (u n) μ)
    (h : Tendsto (fun n => eLpNorm (u n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x, ‖u n x‖ₑ ∂μ) atTop (𝓝 0) := by
  have hc : μ univ ^ (1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ)
  have ht := ENNReal.Tendsto.mul_const h (Or.inr hc)
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
    fun n => ?_
  dsimp only
  rw [← eLpNorm_one_eq_lintegral_enorm]
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) (hm n)

/-- Smooth approximation on a compact subset, in `L²` with the first derivatives and almost
everywhere. -/
theorem LocalH1.approximation [CompleteSpace E] (h : LocalH1 O f A) (hk : IsCompact K)
    (hK : K ⊆ O) :
    ∃ u : ℕ → Domain d → E, (∀ n, ContDiff ℝ ∞ (u n)) ∧
      Tendsto (fun n => eLpNorm (fun x => u n x - f x) 2 (volume.restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (u n) x - A x) 2 (volume.restrict K))
        atTop (𝓝 0) ∧
      ∀ᵐ x ∂volume.restrict K, Tendsto (fun n => u n x) atTop (𝓝 (f x)) := by
  obtain ⟨η,hη,_,hc,hs,⟨U,ho,hsub,he⟩,_⟩ := euclidean_cutoff hk O.isOpen hK
  have ha (i : Fin d) : LocalSquare O (fun x => A x (axis i)) := fun L hL hl =>
    (ContinuousLinearMap.apply ℝ E (axis i)).comp_memLp' (h.first L hL hl)
  have hm := h.value.cutoff hη hc hs
  obtain ⟨ρ,_⟩ := exists_unit_mollifier (V := Domain d)
  have hd (n : ℕ) : 0 < 1 / ((n:ℝ)+1) := by positivity
  have hδ : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let v (n : ℕ) : Domain d → E := ρ.convolve (hd n) fun x => η x • f x
  have hv (n : ℕ) : ContDiff ℝ ∞ (v n) :=
    ρ.contDiff_convolve (hd n) (hm.locallyIntegrable (by norm_num))
  have hstrong {u w : Domain d → E} (hu : MemLp u 2 volume) (hw : EqOn u w K) :
      Tendsto (fun n => eLpNorm (fun x => ρ.convolve (hd n) u x - w x) 2 (volume.restrict K))
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ρ.tendsto_convolve (by norm_num) (by simp) hu hd hδ) (fun _ => zero_le) fun n => ?_
    refine (eLpNorm_congr_ae ((ae_restrict_mem hk.measurableSet).mono fun x hx => ?_)).trans_le
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
    simp only [Pi.sub_apply,hw hx]
  have h₀ : Tendsto (fun n => eLpNorm (fun x => v n x - f x) 2 (volume.restrict K)) atTop (𝓝 0) :=
    hstrong hm fun x hx => by rw [he x (hsub hx),one_smul]
  have h₁ (i : Fin d) : Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (v n) x (axis i) -
      A x (axis i)) 2 (volume.restrict K)) atTop (𝓝 0) := by
    let dη := fun x => fderiv ℝ η x (axis i)
    have hc' : ContDiff ℝ ∞ dη :=
      (hη.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hs' : tsupport dη ⊆ tsupport η := tsupport_fderiv_apply_subset ℝ _
    have hk' : HasCompactSupport dη :=
      (show IsCompact (tsupport η) from hc).of_isClosed_subset (isClosed_tsupport _) hs'
    have hw := (h.weak i).compact_product h.value (ha i) hη hc hs
    let w := fun x => η x • A x (axis i) + dη x • f x
    have hg : MemLp w 2 volume :=
      ((ha i).cutoff hη hc hs).add (h.value.cutoff hc' hk' (hs'.trans hs))
    have hg' : EqOn w (fun x => A x (axis i)) K := by
      intro x hx
      have H : η =ᶠ[𝓝 x] fun _ => 1 := (ho.eventually_mem (hsub hx)).mono he
      simp [w,dη,H.fderiv_eq,H.eq_of_nhds]
    have H (n : ℕ) (x : Domain d) : fderiv ℝ (v n) x (axis i) = ρ.convolve (hd n) w x :=
      ρ.weak_derivative_global (hd n) hw x
    simp_rw [H]
    exact hstrong hg hg'
  have h₂ : Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (v n) x - A x) 2 (volume.restrict K))
      atTop (𝓝 0) := by
    have ht := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ => h₁ i
    rw [Finset.sum_const_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
      fun n => ?_
    have hmeas (i : Fin d) : AEStronglyMeasurable (fun x => ‖fderiv ℝ (v n) x (axis i) -
        A x (axis i)‖) (volume.restrict K) :=
      ((((hv n).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable.sub
        (ha i K hK hk).1).norm
    refine le_trans (eLpNorm_mono_real (g := fun x => ∑ i, ‖fderiv ℝ (v n) x (axis i) -
      A x (axis i)‖) fun x => ?_) ?_
    · refine (fderiv ℝ (v n) x - A x).opNorm_le_bound
        (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun w => ?_
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.sum_repr w]
      rw [map_sum,Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have hax : (EuclideanSpace.basisFun (Fin d) ℝ).toBasis i = axis i := by simp [axis]
      rw [map_smul,norm_smul,mul_comm,hax]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le w i) (norm_nonneg _)
    · have hn := eLpNorm_sum_le (s := Finset.univ) (fun i _ => hmeas i)
        (by norm_num : (1:ℝ≥0∞) ≤ 2)
      refine (le_of_eq ?_).trans (hn.trans (le_of_eq ?_))
      · congr 1
        funext x
        simp
      · exact Finset.sum_congr rfl fun i _ => eLpNorm_norm _
  obtain ⟨ns,hns,hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
    (fun n => (hv n).continuous.aestronglyMeasurable) (h.value K hK hk).1 h₀).exists_seq_tendsto_ae
  exact ⟨fun n => v (ns n),fun n => hv (ns n),h₀.comp hns.tendsto_atTop,h₂.comp hns.tendsto_atTop,
    hae⟩

end Curvature.Restart.Completed
