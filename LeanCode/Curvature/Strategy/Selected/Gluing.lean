import Curvature.Coulomb.Data.ConnectionBounds
import Curvature.Strategy.CapSpaces.CollarGradient

/-!
# Paths on a finite cover by closed intervals

For `st:fd152-4:normal`. Continuity and derivatives on finitely many closed intervals of positive
length give continuity and derivatives on their union, one sided at the ends. The norm derivative
of an `L²` path is the class of the pointwise time derivative, so it agrees at the common points of
the intervals even when two of them meet in one point.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Strategy.Selected

open Connection.Buffer (Cb H)
open Coulomb.Window (BoundedPath SobolevPath)
open Weighted (X)

section Union

variable {ι E : Type*} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A derivative within each member of a finite closed cover is a derivative within the union. -/
theorem derivative_union {J : ι → Set ℝ} (hJ : ∀ j, IsClosed (J j)) {f : ℝ → E} {f' : E} {t : ℝ}
    (h : ∀ j, t ∈ J j → HasDerivWithinAt f f' (J j) t) :
    HasDerivWithinAt f f' (⋃ j, J j) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope,iUnion_sdiff,nhdsWithin_iUnion,tendsto_iSup]
  intro j
  by_cases ht : t ∈ J j
  · exact hasDerivWithinAt_iff_tendsto_slope.mp (h j ht)
  · have hb : 𝓝[J j \ {t}] t = ⊥ := notMem_closure_iff_nhdsWithin_eq_bot.mp fun hc =>
      ht ((hJ j).closure_subset (closure_mono sdiff_subset hc))
    rw [hb]
    exact tendsto_bot

variable {a b : ι → ℝ} {s u : ℝ} (hsu : s < u) (hc : ⋃ j, Icc (a j) (b j) = Icc s u)
include hc

theorem continuous_union {Y : Type*} [TopologicalSpace Y] {f : ℝ → Y}
    (h : ∀ j, ContinuousOn f (Icc (a j) (b j))) : ContinuousOn f (Icc s u) := by
  rw [← hc]
  exact (locallyFinite_of_finite _).continuousOn_iUnion (fun _ => isClosed_Icc) h

include hsu in
theorem smooth_union {f f' : ℝ → E}
    (h : ∀ j, ∀ t ∈ Icc (a j) (b j), HasDerivWithinAt f (f' t) (Icc (a j) (b j)) t)
    (h' : ∀ j, ContinuousOn f' (Icc (a j) (b j))) :
    ContDiffOn ℝ 1 f (Icc s u) ∧ ∀ t ∈ Icc s u, HasDerivWithinAt f (f' t) (Icc s u) t := by
  have hd (t : ℝ) : HasDerivWithinAt f (f' t) (Icc s u) t := by
    rw [← hc]
    exact derivative_union (fun _ => isClosed_Icc) fun j => h j t
  have hu := uniqueDiffOn_Icc hsu
  refine ⟨(contDiffOn_one_iff_derivWithin hu).mpr ⟨fun t _ => (hd t).differentiableWithinAt,?_⟩,
    fun t _ => hd t⟩
  exact (continuous_union hc h').congr fun t ht => (hd t).derivWithin (hu t ht)

end Union

section Classes

variable {Y E : Type*} [MeasurableSpace Y] {μ : Measure Y} [NormedAddCommGroup E]
    {p : ℝ≥0∞} {t : ℝ}

open Classical in
/-- The classes in `L^p` of a family of functions, and zero where a member is not in `L^p`. -/
def classAt (p : ℝ≥0∞) (μ : Measure Y) (f : ℝ → Y → E) (t : ℝ) : Lp E p μ :=
  if h : MemLp (f t) p μ then h.toLp (f t) else 0

theorem classAt_ae {f : ℝ → Y → E} (h : MemLp (f t) p μ) : classAt p μ f t =ᵐ[μ] f t := by
  rw [classAt,dif_pos h]
  exact h.coeFn_toLp

theorem classAt_eq {f : ℝ → Y → E} {w : Lp E p μ} (h : w =ᵐ[μ] f t) : classAt p μ f t = w :=
  Lp.ext ((classAt_ae ((memLp_congr_ae h).mp (Lp.memLp w))).trans h.symm)

variable [NormedSpace ℝ E] [Fact (1 ≤ p)]

/-- The norm derivative of a curve of classes is represented by the pointwise derivative. -/
theorem derivative_ae {J : Set ℝ} (hu : UniqueDiffWithinAt ℝ J t) (ht : t ∈ J)
    {W : ℝ → Lp E p μ} {W' : Lp E p μ} (hd : HasDerivWithinAt W W' J t) {f : ℝ → Y → E}
    {f' : Y → E} (hW : ∀ s ∈ J, W s =ᵐ[μ] f s)
    (hf : ∀ x, HasDerivWithinAt (fun s => f s x) (f' x) J t) : W' =ᵐ[μ] f' := by
  have hd₁ := hasDerivWithinAt_iff_tendsto_slope.mp hd
  haveI : (𝓝[J \ {t}] t).NeBot := accPt_principal_iff_nhdsWithin.mp
    (uniqueDiffWithinAt_iff_accPt.mp hu)
  obtain ⟨r,hr⟩ := exists_seq_tendsto (𝓝[J \ {t}] t)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_nhdsWithin_iff.mp hr).2
  have hr' := hr.comp (tendsto_add_atTop_nat N)
  obtain ⟨φ,hφ,hae⟩ := (tendstoInMeasure_of_tendsto_Lp (hd₁.comp hr')).exists_seq_tendsto_ae
  have hk : ∀ᵐ x ∂μ, ∀ k, (slope W t (r (k+N)) : Y → E) x =
      slope (fun s => f s x) t (r (k+N)) := by
    refine ae_all_iff.mpr fun k => ?_
    have hk := hN (k+N) (Nat.le_add_left _ _)
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_smul (r (k+N) - t)⁻¹ (W (r (k+N)) - W t),
      Lp.coeFn_sub (W (r (k+N))) (W t),hW _ hk.1,hW t ht] with x h₁ h₂ h₃ h₄
    rw [h₁,Pi.smul_apply,h₂,Pi.sub_apply,h₃,h₄,slope_def_module]
  filter_upwards [hae,hk] with x hx hk
  refine tendsto_nhds_unique hx ?_
  have hp := (hasDerivWithinAt_iff_tendsto_slope.mp (hf x)).comp (hr'.comp hφ.tendsto_atTop)
  exact hp.congr fun k => (hk (φ k)).symm

end Classes

section Paths

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Finite ι] {a b : ι → ℝ} {s u : ℝ} (hsu : s < u) (hab : ∀ j, a j < b j)
    (hc : ⋃ j, Icc (a j) (b j) = Icc s u) {f : ℝ → X → V}
include hsu hab hc

/-- Continuous paths in `Hʳ` on the closed intervals are a continuous path on the union. -/
theorem sobolev_union {r : ℕ} {k : ℕ∞} (h : ∀ j, SobolevPath (a j) (b j) k r f) :
    SobolevPath s u 0 r f := by
  classical
  choose F hF he using h
  let G : ℝ → H r V := fun t => if h : ∃ w : H r V, H.value r w =ᵐ[volume] f t then h.choose else 0
  have hG {t : ℝ} {w : H r V} (hw : H.value r w =ᵐ[volume] f t) : G t = w := by
    have h : ∃ w : H r V, H.value r w =ᵐ[volume] f t := ⟨w,hw⟩
    change (if h : ∃ w : H r V, H.value r w =ᵐ[volume] f t then h.choose else 0) = w
    rw [dif_pos h]
    exact H.ext (Lp.ext (h.choose_spec.trans hw.symm))
  refine ⟨G,?_,fun t ht => ?_⟩
  · rw [Connection.Buffer.Path,if_neg hsu.ne]
    refine contDiffOn_zero.mpr (continuous_union hc fun j => ?_)
    have hj := hF j
    rw [Connection.Buffer.Path,if_neg (hab j).ne] at hj
    exact hj.continuousOn.congr fun t ht => hG (he j t ht)
  · obtain ⟨j,hj⟩ := mem_iUnion.mp (hc ▸ ht : t ∈ ⋃ j, Icc (a j) (b j))
    rw [hG (he j t hj)]
    exact he j t hj

/-- A smooth path in `L²` on each interval whose members have a pointwise time derivative is a
continuously differentiable path on the union. Its derivative is the class of the pointwise one. -/
theorem class_union {f' : ℝ → X → V} {k : ℕ∞} (hk : 1 ≤ k)
    (h : ∀ j, SobolevPath (a j) (b j) k 0 f)
    (hd : ∀ t ∈ Icc s u, ∀ x, HasDerivWithinAt (fun r => f r x) (f' t x) (Icc s u) t) :
    ContDiffOn ℝ 1 (classAt 2 volume f) (Icc s u) ∧
      (∀ t ∈ Icc s u, classAt 2 volume f t =ᵐ[volume] f t) ∧
      ContinuousOn (classAt 2 volume f') (Icc s u) ∧
      (∀ t ∈ Icc s u, classAt 2 volume f' t =ᵐ[volume] f' t) ∧
      ∀ t ∈ Icc s u, HasDerivWithinAt (classAt 2 volume f) (classAt 2 volume f' t) (Icc s u) t := by
  choose F hF he using h
  have hs (j : ι) : Icc (a j) (b j) ⊆ Icc s u := hc ▸ subset_iUnion (fun j => Icc (a j) (b j)) j
  let W (j : ι) (t : ℝ) : Lp V 2 (volume : Measure X) := H.value 0 (F j t)
  have hW (j : ι) : ContDiffOn ℝ 1 (W j) (Icc (a j) (b j)) := by
    have hj := hF j
    rw [Connection.Buffer.Path,if_neg (hab j).ne] at hj
    exact (H.value 0).contDiff.comp_contDiffOn (hj.of_le (m := 1) (by exact_mod_cast hk))
  have hu (j : ι) := uniqueDiffOn_Icc (hab j)
  have hD (j : ι) (t : ℝ) (ht : t ∈ Icc (a j) (b j)) :
      HasDerivWithinAt (W j) (derivWithin (W j) (Icc (a j) (b j)) t) (Icc (a j) (b j)) t :=
    (((hW j).differentiableOn (by simp)) t ht).hasDerivWithinAt
  let W' (j : ι) (t : ℝ) : Lp V 2 (volume : Measure X) := derivWithin (W j) (Icc (a j) (b j)) t
  have hf' (j : ι) (t : ℝ) (ht : t ∈ Icc (a j) (b j)) : W' j t =ᵐ[volume] f' t :=
    derivative_ae (hu j t ht) ht (hD j t ht) (he j) fun x => (hd t (hs j ht) x).mono (hs j)
  have h₁ (j : ι) (t : ℝ) (ht : t ∈ Icc (a j) (b j)) : classAt 2 volume f t = W j t :=
    classAt_eq (he j t ht)
  have h₂ (j : ι) (t : ℝ) (ht : t ∈ Icc (a j) (b j)) :
      classAt 2 volume f' t = W' j t := classAt_eq (hf' j t ht)
  have h₃ (j : ι) : ContinuousOn (classAt 2 volume f') (Icc (a j) (b j)) :=
    ((hW j).continuousOn_derivWithin (hu j) le_rfl).congr (h₂ j)
  obtain ⟨h₄,h₅⟩ := smooth_union hsu hc (f := classAt 2 volume f) (f' := classAt 2 volume f')
    (fun j t ht => by
      rw [h₂ j t ht]
      exact (hD j t ht).congr (h₁ j) (h₁ j t ht)) h₃
  refine ⟨h₄,fun t ht => ?_,continuous_union hc h₃,fun t ht => ?_,h₅⟩
  · obtain ⟨j,hj⟩ := mem_iUnion.mp (hc ▸ ht : t ∈ ⋃ j, Icc (a j) (b j))
    rw [h₁ j t hj]
    exact he j t hj
  · obtain ⟨j,hj⟩ := mem_iUnion.mp (hc ▸ ht : t ∈ ⋃ j, Icc (a j) (b j))
    rw [h₂ j t hj]
    exact hf' j t hj

end Paths

section Three

local instance : Fact ((1:ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {a b C : ℝ} {f : ℝ → X → V} {k : ℕ∞}

/-- A continuous path in `L²` with uniformly bounded members is continuous in `L³`. -/
theorem continuous_three (hab : a < b) (h : SobolevPath a b k 0 f)
    (hC : ∀ t ∈ Icc a b, ∀ x, ‖f t x‖ ≤ C) :
    ContinuousOn (classAt 3 volume f) (Icc a b) ∧
      ∀ t ∈ Icc a b, classAt 3 volume f t =ᵐ[volume] f t := by
  obtain ⟨F,hF,he⟩ := h
  rw [Connection.Buffer.Path,if_neg hab.ne] at hF
  let W (t : ℝ) : Lp V 2 (volume : Measure X) := H.value 0 (F t)
  have hW : ContinuousOn W (Icc a b) := (H.value 0).continuous.comp_continuousOn hF.continuousOn
  have hm (t : ℝ) (ht : t ∈ Icc a b) : AEStronglyMeasurable (f t) volume :=
    (Lp.aestronglyMeasurable (W t)).congr (he t ht)
  have h₂ (t : ℝ) (ht : t ∈ Icc a b) : MemLp (f t) 2 volume :=
    (memLp_congr_ae (he t ht)).mp (Lp.memLp _)
  have key {φ : X → V} (hφ : MemLp φ 2 volume) {K : ℝ} (hK : ∀ x, ‖φ x‖ ≤ K) :
      eLpNorm φ 3 volume ≤ eLpNorm φ 2 volume ^ (2/3:ℝ) * ENNReal.ofReal K ^ (1/3:ℝ) := by
    obtain ⟨ψ,hψ,hae⟩ := hφ.1
    have hn : eLpNorm φ ⊤ volume ≤ ENNReal.ofReal K := by
      rw [eLpNorm_exponent_top]
      exact eLpNormEssSup_le_of_ae_bound (.of_forall hK)
    rw [eLpNorm_congr_ae hae] at hn ⊢
    rw [eLpNorm_congr_ae hae]
    exact (CapSpaces.three_le hψ.norm.measurable).trans
      (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hn (by norm_num)))
  have h₃ (t : ℝ) (ht : t ∈ Icc a b) : MemLp (f t) 3 volume :=
    ⟨hm t ht,(key (h₂ t ht) (hC t ht)).trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (h₂ t ht).2.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))⟩
  refine ⟨fun t ht => ?_,fun t ht => classAt_ae (h₃ t ht)⟩
  rw [ContinuousWithinAt,tendsto_iff_edist_tendsto_0]
  have hz : Tendsto (fun r => edist (W r) (W t) ^ (2/3:ℝ) * ENNReal.ofReal (C + C) ^ (1/3:ℝ))
      (𝓝[Icc a b] t) (𝓝 0) := by
    have h := tendsto_iff_edist_tendsto_0.mp (hW t ht)
    have h' := (ENNReal.continuous_rpow_const (y := (2/3:ℝ))).continuousAt.tendsto.comp h
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h'
    have h'' := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (C + C) ^ (1/3:ℝ)) h'
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))
    rwa [zero_mul] at h''
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have e₃ : edist (classAt 3 volume f r) (classAt 3 volume f t) =
      eLpNorm (fun x => f r x - f t x) 3 volume := by
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae ((classAt_ae (h₃ r hr)).sub (classAt_ae (h₃ t ht)))
  have e₂ : edist (W r) (W t) = eLpNorm (fun x => f r x - f t x) 2 volume := by
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae ((he r hr).sub (he t ht))
  rw [e₃,e₂]
  exact key ((h₂ r hr).sub (h₂ t ht)) fun x =>
    (norm_sub_le _ _).trans (add_le_add (hC r hr x) (hC t ht x))

end Three

section Bounded

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The first two differentials of a function in `C_b^2`. -/
theorem bounded_differentials (w : Cb 2 V) (x : X) : ‖fderiv ℝ (Cb.field w) x‖ ≤ 9 * ‖w‖ ∧
    ‖fderiv ℝ (fderiv ℝ (Cb.field w)) x‖ ≤ 9 * ‖w‖ := by
  have hp (i : Fin 3) : ‖(EuclideanSpace.proj i : X →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]
      exact PiLp.norm_apply_le v i
  have hv (α : Weighted.JetIndex 2) (y : X) : ‖w.val α y‖ ≤ ‖w‖ :=
    ((w.val α).norm_coe_le_norm y).trans (PiLp.norm_apply_le _ _)
  have key (α : Weighted.JetIndex 2) (hα : Weighted.degree α.val < 2) (y : X) :
      ‖fderiv ℝ (w.val α) y‖ ≤ 3 * ‖w‖ := by
    rw [(Cb.differential w α hα).2]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq
      (by simp : ∑ _ : Fin 3, ‖w‖ = 3 * ‖w‖))
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact (mul_le_mul (hp i) (hv _ y) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h₀ : Weighted.degree (Connection.Buffer.zero 2).val < 2 := by
    simp [Connection.Buffer.zero]
  refine ⟨(key _ h₀ x).trans (by nlinarith [norm_nonneg w]),?_⟩
  have he : fderiv ℝ (Cb.field w) = fun y => ∑ i, (EuclideanSpace.proj i : X →L[ℝ] ℝ).smulRight
      (w.val (Connection.Buffer.advance _ h₀ i) y) := (Cb.differential w _ h₀).2
  have hd (i : Fin 3) : Weighted.degree (Connection.Buffer.advance _ h₀ i).val < 2 := by
    simp [Connection.Buffer.zero,Connection.Buffer.advance,Weighted.degree_unit]
  let T (i : Fin 3) : V →L[ℝ] X →L[ℝ] V :=
    ContinuousLinearMap.smulRightL ℝ X V (EuclideanSpace.proj i : X →L[ℝ] ℝ)
  have hT (i : Fin 3) : ‖T i‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    change ‖(EuclideanSpace.proj i : X →L[ℝ] ℝ).smulRight v‖ ≤ _
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right (hp i) (norm_nonneg v)
  have hs : HasFDerivAt (fderiv ℝ (Cb.field w))
      (∑ i, (T i).comp (fderiv ℝ (w.val (Connection.Buffer.advance _ h₀ i)) x)) x := by
    rw [he]
    exact HasFDerivAt.fun_sum fun i _ =>
      (T i).hasFDerivAt.comp x ((Cb.differential w _ (hd i)).1 x).hasFDerivAt
  rw [hs.fderiv]
  have hn : ∑ _ : Fin 3, 3 * ‖w‖ = 9 * ‖w‖ := by
    rw [Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
    ring
  refine ((norm_sum_le Finset.univ fun i => (T i).comp
    (fderiv ℝ (w.val (Connection.Buffer.advance _ h₀ i)) x)).trans
      (Finset.sum_le_sum fun i _ => ?_)).trans_eq hn
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (hT i) (key _ (hd i) x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

/-- Uniform bounds for the first two differentials on a finite cover by closed intervals. -/
theorem bounded_union {ι : Type*} [Finite ι] {a b : ι → ℝ} {K : Set ℝ} (hab : ∀ j, a j < b j)
    (hc : ⋃ j, Icc (a j) (b j) = K) {f : ℝ → X → V} {k : ℕ∞}
    (h : ∀ j, BoundedPath (a j) (b j) k 2 f) : ∃ C : ℝ, ∀ t ∈ K, ∀ x,
      ‖fderiv ℝ (f t) x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ (f t)) x‖ ≤ C := by
  have hj (j : ι) : ∃ C : ℝ, ∀ t ∈ Icc (a j) (b j), ∀ x,
      ‖fderiv ℝ (f t) x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ (f t)) x‖ ≤ C := by
    obtain ⟨F,hF,he⟩ := h j
    rw [Connection.Buffer.Path,if_neg (hab j).ne] at hF
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF.continuousOn
    refine ⟨9 * C,fun t ht x => ?_⟩
    rw [← he t ht]
    have hb := bounded_differentials (F t) x
    have hn := mul_le_mul_of_nonneg_left (hC t ht) (by norm_num : (0:ℝ) ≤ 9)
    exact ⟨hb.1.trans hn,hb.2.trans hn⟩
  choose C hC using hj
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  refine ⟨B,fun t ht x => ?_⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hc ▸ ht : t ∈ ⋃ j, Icc (a j) (b j))
  have hle : C j ≤ B := hB (mem_range_self j)
  exact ⟨(hC j t hj x).1.trans hle,(hC j t hj x).2.trans hle⟩

end Bounded
end Curvature.Strategy.Selected
