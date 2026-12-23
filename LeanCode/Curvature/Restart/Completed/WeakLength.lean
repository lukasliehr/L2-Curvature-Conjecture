import Curvature.Restart.Completed.Compatibility
import Curvature.Restart.Completed.LocalH1

/-!
# The weak derivative of the length of a covector

Second part of `st:fm160-1:weak-calculus`. Smooth approximants of an `H¹_loc` covector have
classical regularized lengths. On a compact set the metric and its connection coefficients are
bounded, the covariant derivatives converge in `L²`, and the remaining factor converges almost
everywhere and is bounded. The derivatives therefore converge in `L¹`. Letting `δ → 0` in the
same formula gives the weak derivative of the length itself.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff RealInnerProductSpace Topology Distributions
noncomputable section

namespace Curvature.Restart.Completed

open Chart (Form christoffel)
open Sobolev

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {O : Opens (Domain d)} {g : Domain d → Form (Domain d)} {K : Set (Domain d)}
    {U W : Domain d → Domain d →L[ℝ] F} {P Q : Domain d → Domain d →L[ℝ] Domain d →L[ℝ] F}
    {δ : ℝ}

section Components

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {A : Domain d → Domain d →L[ℝ] G}

/-- A linear map is a sum of fixed operators applied to its values on the axes. -/
theorem exists_reconstruct (d : ℕ) (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] :
    ∃ R : Fin d → G →L[ℝ] (Domain d →L[ℝ] G), ∀ L : Domain d →L[ℝ] G,
      ∑ i, R i (L (axis i)) = L := by
  refine ⟨fun i => ContinuousLinearMap.smulRightL ℝ (Domain d) G (EuclideanSpace.proj i),
    fun L => ?_⟩
  ext v
  rw [apply_eq_sum L v,sum_apply]
  rfl

theorem memLp_reconstruct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure (Domain d)} {R : Fin d → G →L[ℝ] E} {u : Fin d → Domain d → G} {f : Domain d → E}
    (hu : ∀ i, MemLp (u i) 2 μ) (hf : ∀ x, ∑ i, R i (u i x) = f x) : MemLp f 2 μ := by
  have hs : MemLp (fun x => ∑ i, R i (u i x)) 2 μ :=
    memLp_finsetSum _ fun i _ => (R i).comp_memLp' (hu i)
  exact hs.ae_eq (.of_forall hf)

/-- Square integrability may be checked on the axes. -/
theorem localSquare_of_apply (h : ∀ i, LocalSquare O fun x => A x (axis i)) : LocalSquare O A := by
  obtain ⟨R,hR⟩ := exists_reconstruct d G
  exact fun K hK hk => memLp_reconstruct (R := R) (fun i => h i K hK hk) fun x => hR (A x)

theorem localSquare_apply (h : LocalSquare O A) (v : Domain d) :
    LocalSquare O fun x => A x v := fun K hK hk =>
  (ContinuousLinearMap.apply ℝ G v).comp_memLp' (h K hK hk)

end Components

/-- The connection term is measurable when both factors are. -/
theorem connection_measurable {X V G : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure X}
    {Z : X → V →L[ℝ] G} {Γ : X → V →L[ℝ] V →L[ℝ] V} (hZ : AEStronglyMeasurable Z μ)
    (hΓ : AEStronglyMeasurable Γ μ) :
    AEStronglyMeasurable (fun x => (ContinuousLinearMap.compL ℝ V V G (Z x)).comp (Γ x)) μ := by
  have hc : Continuous fun p : (V →L[ℝ] G) × (V →L[ℝ] V →L[ℝ] V) =>
      (ContinuousLinearMap.compL ℝ V V G p.1).comp p.2 :=
    ((ContinuousLinearMap.compL ℝ V V G).continuous.comp continuous_fst).clm_comp continuous_snd
  have hp : AEStronglyMeasurable (fun x => (Z x,Γ x)) μ := hZ.prodMk hΓ
  exact hc.comp_aestronglyMeasurable hp

theorem connection_norm_le {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (Z : V →L[ℝ] G) (Γ : V →L[ℝ] V →L[ℝ] V) :
    ‖(ContinuousLinearMap.compL ℝ V V G Z).comp Γ‖ ≤ ‖Γ‖ * ‖Z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖Z.comp (Γ v)‖ ≤ _
  refine (Z.opNorm_comp_le _).trans ?_
  rw [mul_comm ‖Γ‖,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Γ.le_opNorm v) (norm_nonneg _)

/-- A bound on a compact set for a continuous field of operators. -/
theorem exists_bound {X G : Type*} [TopologicalSpace X] [NormedAddCommGroup G] {K : Set X}
    (hk : IsCompact K) {f : X → G} (hf : ContinuousOn f K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hf
  exact ⟨max C 0,le_max_right _ _,fun x hx => (hC x hx).trans (le_max_left _ _)⟩

theorem memLp_apply {X V G : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure X} {A : X → V →L[ℝ] G}
    (h : MemLp A 2 μ) (v : V) : MemLp (fun x => A x v) 2 μ :=
  (ContinuousLinearMap.apply ℝ G v).comp_memLp' h

/-- Convergence in `L¹` from a pointwise bound by three terms which converge in `L¹`. -/
theorem tendsto_split {X G₁ G₂ : Type*} [MeasurableSpace X] [NormedAddCommGroup G₁]
    [NormedAddCommGroup G₂] {μ : Measure X} {s e : ℕ → X → ℝ} {f : X → ℝ} {a : ℕ → X → G₁}
    {b : ℕ → X → G₂} {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hma : ∀ n, AEStronglyMeasurable (a n) μ) (hmb : ∀ n, AEStronglyMeasurable (b n) μ)
    (ha : Tendsto (fun n => ∫⁻ x, ‖a n x‖ₑ ∂μ) atTop (𝓝 0))
    (hb : Tendsto (fun n => ∫⁻ x, ‖b n x‖ₑ ∂μ) atTop (𝓝 0))
    (he : Tendsto (fun n => ∫⁻ x, ‖e n x‖ₑ ∂μ) atTop (𝓝 0))
    (h : ∀ n, ∀ᵐ x ∂μ, |s n x - f x| ≤ C * (‖a n x‖ + c * ‖b n x‖) + |e n x|) :
    Tendsto (fun n => ∫⁻ x, ‖s n x - f x‖ₑ ∂μ) atTop (𝓝 0) := by
  have ht := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C)
    (ha.add (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c) hb
      (.inr ENNReal.ofReal_ne_top))) (.inr ENNReal.ofReal_ne_top)).add he
  simp only [mul_zero,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
    fun n => ?_
  dsimp only
  have hm : AEMeasurable (fun x => ENNReal.ofReal C * (‖a n x‖ₑ + ENNReal.ofReal c * ‖b n x‖ₑ)) μ :=
    ((hma n).enorm.add ((hmb n).enorm.const_mul _)).const_mul _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left' (hma n).enorm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left' hm]
  refine lintegral_mono_ae ?_
  filter_upwards [h n] with x hx
  rw [← ofReal_norm (s n x - f x),← ofReal_norm (a n x),← ofReal_norm (b n x),← ofReal_norm (e n x),
    ← ENNReal.ofReal_mul hc,← ENNReal.ofReal_add (norm_nonneg _) (by positivity),
    ← ENNReal.ofReal_mul hC,← ENNReal.ofReal_add (by positivity) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hx

theorem smooth_measurable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure (Domain d)} {u : Domain d → G} (hu : ContDiff ℝ ∞ u) :
    AEStronglyMeasurable u μ ∧ AEStronglyMeasurable (fderiv ℝ u) μ :=
  ⟨hu.continuous.aestronglyMeasurable,(hu.continuous_fderiv (by simp)).aestronglyMeasurable⟩

/-- Dominated convergence in `L¹` for real functions. -/
theorem tendsto_dominated {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : ℕ → X → ℝ}
    {f b : X → ℝ} (hu : ∀ n, AEStronglyMeasurable (u n) μ) (hb : Integrable b μ)
    (h₁ : ∀ n, ∀ᵐ x ∂μ, |u n x| ≤ b x)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫⁻ x, ‖u n x - f x‖ₑ ∂μ) atTop (𝓝 0) := by
  simpa only [ofReal_norm] using
    tendsto_lintegral_norm_of_dominated_convergence hu hb.2 h₁ h

section Bounds

variable (hg : IsPositiveOn g O) (hK : K ⊆ O) (hk : IsCompact K)
include hg hK hk

/-- On a compact set the metric length is bounded by the operator norm. -/
theorem length_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ Z : Domain d →L[ℝ] F,
    length (g x) Z ≤ C * ‖Z‖ := by
  have hc : ContinuousOn (fun x => √(∑ i, ∑ j, |inv (g x) i j|)) K := by
    refine (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_).sqrt
    exact ((smooth_inv hg.toIsMetricOn i j).continuousOn.mono hK).abs
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc
  refine ⟨max C 0,le_max_right _ _,fun x hx Z => (length_le (g x) Z).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  exact (le_abs_self _).trans ((hC x hx).trans (le_max_left _ _))

theorem christoffel_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖christoffel g x‖ ≤ C :=
  exists_bound hk (hg.smooth_christoffel.continuousOn.mono hK)

theorem pair_measurable (hU : AEStronglyMeasurable U (volume.restrict K))
    (hW : AEStronglyMeasurable W (volume.restrict K)) :
    AEStronglyMeasurable (fun x => pair (g x) (U x) (W x)) (volume.restrict K) := by
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
  exact (((smooth_inv hg.toIsMetricOn i j).continuousOn.mono hK).aestronglyMeasurable
    hk.measurableSet).mul
      (((ContinuousLinearMap.apply ℝ F (axis i)).continuous.comp_aestronglyMeasurable hU).inner
        ((ContinuousLinearMap.apply ℝ F (axis j)).continuous.comp_aestronglyMeasurable hW))

theorem slope_measurable (hP : AEStronglyMeasurable P (volume.restrict K))
    (hU : AEStronglyMeasurable U (volume.restrict K)) (v : Domain d) (δ : ℝ) :
    AEStronglyMeasurable (fun x => slope (g x) (P x) (U x) δ v) (volume.restrict K) := by
  have h₁ := pair_measurable hg hK hk
    ((ContinuousLinearMap.apply ℝ (Domain d →L[ℝ] F) v).continuous.comp_aestronglyMeasurable hP) hU
  have h₂ := ((pair_measurable hg hK hk hU hU).aemeasurable.add_const (δ ^ 2)).sqrt
  refine (h₁.aemeasurable.div h₂).aestronglyMeasurable.congr (.of_forall fun x => ?_)
  exact (slope_apply (P x) (U x) δ v).symm

theorem covariant_measurable (hU : AEStronglyMeasurable U (volume.restrict K))
    (hP : AEStronglyMeasurable P (volume.restrict K)) :
    AEStronglyMeasurable (covariant g U P) (volume.restrict K) := by
  have hΓ := (hg.smooth_christoffel.continuousOn.mono hK).aestronglyMeasurable hk.measurableSet
    (μ := volume)
  exact hP.sub (connection_measurable hU hΓ)

end Bounds

theorem covariant_norm_le (x : Domain d) :
    ‖covariant g U P x‖ ≤ ‖P x‖ + ‖christoffel g x‖ * ‖U x‖ := by
  have h := norm_sub_le (P x) ((ContinuousLinearMap.compL ℝ (Domain d) (Domain d) F (U x)).comp
    (christoffel g x))
  exact h.trans (add_le_add_right (connection_norm_le (U x) (christoffel g x)) _)

theorem covariant_sub (x : Domain d) : covariant g U P x - covariant g W Q x =
    covariant g (fun y => U y - W y) (fun y => P y - Q y) x := by
  ext v w
  simp only [covariant,sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.compL_apply]
  abel

/-- The covariant derivative of an `H¹_loc` covector is locally square integrable. -/
theorem covariant_local (hg : IsPositiveOn g O) (hU : LocalSquare O U) (hP : LocalSquare O P) :
    LocalSquare O (covariant g U P) := by
  intro K hK hk
  obtain ⟨C,hC,hb⟩ := christoffel_bound hg hK hk
  refine ((hP K hK hk).norm.add ((hU K hK hk).norm.const_mul C)).mono'
    (covariant_measurable hg hK hk (hU K hK hk).1 (hP K hK hk).1) ?_
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  exact (covariant_norm_le x).trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)) _)

theorem slope_sub (B : Form (Domain d)) (A C : Domain d →L[ℝ] Domain d →L[ℝ] F)
    (Z : Domain d →L[ℝ] F) (δ : ℝ) (v : Domain d) :
    slope B A Z δ v - slope B C Z δ v = slope B (A - C) Z δ v := by
  simp only [slope_apply,← sub_div,sub_apply]
  congr 1
  simp_rw [pair,sub_apply,inner_sub_left,mul_sub,Finset.sum_sub_distrib]

theorem slope_local (hg : IsPositiveOn g O) (hU : LocalSquare O U) (hP : LocalSquare O P)
    (δ : ℝ) : LocalSquare O fun x => slope (g x) (P x) (U x) δ := by
  refine localSquare_of_apply fun i K hK hk => ?_
  obtain ⟨C,hC,hb⟩ := length_bound (F := F) hg hK hk
  refine ((localSquare_apply hP (axis i) K hK hk).norm.const_mul C).mono'
    (slope_measurable hg hK hk (hP K hK hk).1 (hU K hK hk).1 _ _) ?_
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  exact ((hg.form (hK hx)).slope_direction _ _ _ _).trans (hb x hx _)

theorem regular_local (hg : IsPositiveOn g O) (hU : LocalSquare O U) (hδ : 0 ≤ δ) :
    LocalSquare O (regular g δ U) := by
  intro K hK hk
  obtain ⟨C,hC,hb⟩ := length_bound (F := F) hg hK hk
  have hm := (((pair_measurable hg hK hk (hU K hK hk).1 (hU K hK hk).1).aemeasurable.add_const
    (δ ^ 2)).sqrt.sub_const δ).aestronglyMeasurable
  refine ((hU K hK hk).norm.const_mul C).mono' hm ?_
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  have hr := regular_range (U := U) hδ (hg.form (hK hx))
  rw [Real.norm_eq_abs]
  exact (abs_of_nonneg hr.1).trans_le (hr.2.trans (hb x hx _))

/-- Continuity of the slope in the covector for a positive regularization. -/
theorem slope_tendsto {B : Form (Domain d)} (hB : Positive B) (hδ : 0 < δ)
    (A : Domain d →L[ℝ] Domain d →L[ℝ] F) (v : Domain d) {Z : ℕ → Domain d →L[ℝ] F}
    {Y : Domain d →L[ℝ] F} (h : Tendsto Z atTop (𝓝 Y)) :
    Tendsto (fun n => slope B A (Z n) δ v) atTop (𝓝 (slope B A Y δ v)) := by
  have he (i : Fin d) : Tendsto (fun n => Z n (axis i)) atTop (𝓝 (Y (axis i))) :=
    ((ContinuousLinearMap.apply ℝ F (axis i)).continuous.tendsto Y).comp h
  have h₁ : Tendsto (fun n => pair B (A v) (Z n)) atTop (𝓝 (pair B (A v) Y)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (tendsto_const_nhds.inner (he j)).const_mul _
  have h₂ : Tendsto (fun n => pair B (Z n) (Z n)) atTop (𝓝 (pair B Y Y)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((he i).inner (he j)).const_mul _
  simp only [slope_apply]
  refine h₁.div ((h₂.add_const (δ ^ 2)).sqrt) (Real.sqrt_ne_zero'.mpr ?_)
  exact add_pos_of_nonneg_of_pos (hB.pair_nonneg Y) (by positivity)

/-- The limit of the slope as the regularization is removed. -/
theorem slope_tendsto_zero {B : Form (Domain d)} (hB : Positive B)
    (A : Domain d →L[ℝ] Domain d →L[ℝ] F) (Y : Domain d →L[ℝ] F) (v : Domain d) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => slope B A Y (t n) v) atTop (𝓝 (slope B A Y 0 v)) := by
  by_cases hY : Y = 0
  · have hz (s : ℝ) : slope B A Y s v = 0 := by
      rw [slope_apply,hY]
      simp [pair]
    simp_rw [hz]
    exact tendsto_const_nhds
  · simp only [slope_apply]
    refine tendsto_const_nhds.div (((ht.pow 2).const_add _).sqrt) (Real.sqrt_ne_zero'.mpr ?_)
    have h := hB.length_sq Y
    have hl : length B Y ≠ 0 := mt (hB.length_eq_zero Y).mp hY
    rw [← h]
    positivity

/-- Dominated convergence for the slopes of a fixed tensor. -/
theorem slope_integral_tendsto (hg : IsPositiveOn g O) (hK : K ⊆ O) (hk : IsCompact K)
    (hP : MemLp P 2 (volume.restrict K)) {Z : ℕ → Domain d → Domain d →L[ℝ] F}
    (hZ : ∀ n, AEStronglyMeasurable (Z n) (volume.restrict K)) {t : ℕ → ℝ} (v : Domain d)
    (h : ∀ᵐ x ∂volume.restrict K, Tendsto (fun n => slope (g x) (P x) (Z n x) (t n) v) atTop
      (𝓝 (slope (g x) (P x) (U x) δ v))) :
    Tendsto (fun n => ∫⁻ x in K, ‖slope (g x) (P x) (Z n x) (t n) v -
      slope (g x) (P x) (U x) δ v‖ₑ) atTop (𝓝 0) := by
  haveI : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hk.measure_lt_top⟩
  obtain ⟨C,hC,hb⟩ := length_bound (F := F) hg hK hk
  have hi : Integrable (fun x => C * ‖P x v‖) (volume.restrict K) :=
    ((memLp_apply hP v).integrable (by norm_num)).norm.const_mul C
  refine tendsto_dominated (fun n => slope_measurable hg hK hk hP.1 (hZ n) v _) hi (fun n => ?_) h
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  exact ((hg.form (hK hx)).slope_direction _ _ _ _).trans (hb x hx _)

/-- Convergence on `K` implies local convergence in its interior. -/
theorem tendstoLocal_of_set {G : Type*} [NormedAddCommGroup G] {u : ℕ → Domain d → G}
    {f : Domain d → G} (h : Tendsto (fun n => ∫⁻ x in K, ‖u n x - f x‖ₑ) atTop (𝓝 0)) :
    TendstoLocalL1 ⟨interior K,isOpen_interior⟩ u atTop f := fun _ hL _ =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun _ =>
    lintegral_mono' (Measure.restrict_mono (hL.trans interior_subset) le_rfl) fun _ => le_rfl

/-- The weak derivative of the regularized length of an `H¹_loc` covector. -/
theorem regular_weak [CompleteSpace F] (hg : IsPositiveOn g O) (hU : LocalH1 O U P)
    (hδ : 0 < δ) :
    LocalH1 O (regular g δ U) fun x => slope (g x) (covariant g U P x) (U x) δ := by
  have hD := covariant_local hg hU.value hU.first
  refine ⟨regular_local hg hU.value hδ.le,slope_local hg hU.value hD δ,fun i => ?_⟩
  refine weakDeriv_of_interior fun K hK hk => ?_
  haveI : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hk.measure_lt_top⟩
  have hi : (⟨interior K,isOpen_interior⟩ : Opens (Domain d)) ≤ O := interior_subset.trans hK
  obtain ⟨u,hu,h₀,h₁,hae⟩ := hU.approximation hk hK
  obtain ⟨C,hC,hb⟩ := length_bound (F := F) hg hK hk
  obtain ⟨c,hc,hΓ⟩ := christoffel_bound hg hK hk
  have hu₀ (n : ℕ) := smooth_measurable (μ := volume.restrict K) (hu n)
  have hm (n : ℕ) : AEStronglyMeasurable (fun x => u n x - U x) (volume.restrict K) :=
    (hu₀ n).1.sub (hU.value K hK hk).1
  have hm' (n : ℕ) : AEStronglyMeasurable (fun x => fderiv ℝ (u n) x - P x) (volume.restrict K) :=
    (hu₀ n).2.sub (hU.first K hK hk).1
  have t₀ := tendsto_one_of_two hm h₀
  have t₁ := tendsto_one_of_two hm' h₁
  have hw (n : ℕ) : HasWeakDeriv volume ⟨interior K,isOpen_interior⟩ [axis i]
      (regular g δ (u n)) fun x => slope (g x) (covariant g (u n) (fderiv ℝ (u n)) x) (u n x) δ
        (axis i) := by
    have hr : ContDiffOn ℝ 1 (regular g δ (u n)) O :=
      regular_smooth (n := 1) hg hδ ((hu n).of_le (by simp)).contDiffOn
    refine (hasWeakDeriv_of_contDiffOn (hr.mono hi) (axis i)).congr EventuallyEq.rfl ?_
    filter_upwards [ae_restrict_mem (isOpen_interior (s := K)).measurableSet] with x hx
    rw [regular_deriv hg (hi hx) hδ ((hu n).differentiable (by simp) x)]
  refine HasWeakDeriv.closed_one hw ?_ ?_ (tendstoLocal_of_set ?_) (tendstoLocal_of_set ?_)
  · exact localSquare_locallyIntegrable (localSquare_mono (regular_local hg hU.value hδ.le) hi)
  · exact localSquare_locallyIntegrable (localSquare_mono
      (localSquare_apply (slope_local hg hU.value hD δ) (axis i)) hi)
  · have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) t₀ (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
      fun n => ?_
    dsimp only
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul hC,Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal ((regular_sub_le (hg.form (hK hx)) U).trans (hb x hx _))
  · refine tendsto_split hC hc hm' hm t₁ t₀ (slope_integral_tendsto (δ := δ) (t := fun _ => δ)
      hg hK hk (hD K hK hk) (fun n => (hu₀ n).1) (axis i) (by
        filter_upwards [hae,ae_restrict_mem hk.measurableSet] with x hx hx'
        exact slope_tendsto (hg.form (hK hx')) hδ _ _ hx)) fun n => ?_
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    have hs := slope_sub (g x) (covariant g (u n) (fderiv ℝ (u n)) x) (covariant g U P x) (u n x) δ
      (axis i)
    have hn : |slope (g x) (covariant g (u n) (fderiv ℝ (u n)) x) (u n x) δ (axis i) -
        slope (g x) (covariant g U P x) (u n x) δ (axis i)| ≤
          C * (‖fderiv ℝ (u n) x - P x‖ + c * ‖u n x - U x‖) := by
      rw [hs,covariant_sub]
      refine ((hg.form (hK hx)).slope_direction _ _ _ _).trans ((hb x hx _).trans
        (mul_le_mul_of_nonneg_left ?_ hC))
      refine (ContinuousLinearMap.le_opNorm _ (axis i)).trans ?_
      rw [norm_axis,mul_one]
      exact (covariant_norm_le x).trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (hΓ x hx) (norm_nonneg _)) _)
    exact (abs_sub_le _ _ _).trans (add_le_add_left hn _)

/-- The weak derivative of the length. It vanishes where the covector does. -/
theorem length_weak [CompleteSpace F] (hg : IsPositiveOn g O) (hU : LocalH1 O U P) :
    LocalH1 O (fun x => length (g x) (U x)) fun x => slope (g x) (covariant g U P x) (U x) 0 := by
  have hD := covariant_local hg hU.value hU.first
  have hl : LocalSquare O (fun x => length (g x) (U x)) := by
    rw [← regular_zero]
    exact regular_local hg hU.value le_rfl
  refine ⟨hl,slope_local hg hU.value hD 0,fun i => ?_⟩
  refine weakDeriv_of_interior fun K hK hk => ?_
  haveI : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hk.measure_lt_top⟩
  have hi : (⟨interior K,isOpen_interior⟩ : Opens (Domain d)) ≤ O := interior_subset.trans hK
  have hp (n : ℕ) : 0 < 1 / ((n:ℝ)+1) := by positivity
  have hz : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine HasWeakDeriv.closed_one
    (F := fun n : ℕ => regular g (1 / ((n:ℝ)+1)) U) (fun n => HasWeakDeriv.restrict
      ((regular_weak hg hU (hp n)).weak i) hi) ?_ ?_ (tendstoLocal_of_set ?_)
        (tendstoLocal_of_set ?_)
  · exact localSquare_locallyIntegrable (localSquare_mono hl hi)
  · exact localSquare_locallyIntegrable (localSquare_mono
      (localSquare_apply (slope_local hg hU.value hD 0) (axis i)) hi)
  · have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n:ℝ)+1)) * volume K) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hz)
        (.inr hk.measure_lt_top.ne : ENNReal.ofReal 0 ≠ 0 ∨ volume K ≠ ⊤)
      rwa [ENNReal.ofReal_zero,zero_mul] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
      fun n => ?_
    dsimp only
    rw [← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    rw [← ofReal_norm,Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr := regular_range (U := U) (hp n).le (hg.form (hK hx))
    have hl' : length (g x) (U x) ≤ √(pair (g x) (U x) (U x) + (1 / ((n:ℝ)+1)) ^ 2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hr.2),regular]
    linarith
  · exact slope_integral_tendsto (δ := 0) hg hK hk (hD K hK hk)
      (fun _ => (hU.value K hK hk).1) (axis i) (by
        filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
        exact slope_tendsto_zero (hg.form (hK hx)) _ _ _ hz)

end Curvature.Restart.Completed
