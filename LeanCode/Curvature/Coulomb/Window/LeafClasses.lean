import Curvature.Coulomb.Window.CoordinateLeaf

/-!
# The coordinate class of one-forms and its weak covariant derivative

For Lemma `st:fd043-1:window-spaces`. The weak covariant derivative of a one-form with components
in `H¹(ℝ³)` is its gradient minus the connection term, in every chart of the maximal atlas. The
intrinsic class `H¹_ext(g;V)` is therefore the coordinate class with an equivalent norm.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold BoundedContinuousFunction
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Elliptic (H1 Form L2Field WeakGradient)
open Window (EquivalentNorm slotL sum_slotL testH testH_ae testH_dense)
open Einstein.Iteration (productL2 productL2_ae)
open Sobolev (axis HasWeakDeriv classicalGradient)

local notation "I" => 𝓘(ℝ, X)
local notation "ξ" => OpenPartialHomeomorph.refl X

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Weak gradients of one-forms may be checked on the components. -/
theorem weakGradient_components [CompleteSpace V] {f : X → Form V} {G : X → Form (Form V)}
    (h : ∀ i j, HasWeakDeriv volume ⊤ [axis i] (fun x => f x j) fun x => G x i j) :
    WeakGradient ⊤ f G := by
  have hi (i : Fin 3) : HasWeakDeriv volume ⊤ [axis i] f fun x => G x i := by
    have hs := HasWeakDeriv.finset_sum Finset.univ fun j _ => (h i j).postcomp (slotL V j)
    refine hs.congr (.of_eq ?_) (.of_eq ?_)
    · exact funext fun x => sum_slotL (f x)
    · exact funext fun x => sum_slotL (G x i)
  exact ⟨(hi 0).source, hi⟩

/-- A smooth one-form in Cartesian components. -/
theorem smooth_fieldOne {φ : X → Form V} (hφ : ContDiff ℝ ∞ φ) : Smooth (fieldOne φ) := by
  refine slotArray_smooth ?_
  rw [slotArray_one]
  exact (slotsOne V).contDiff.comp hφ

theorem entry_fieldOne (F : X → Form V) (J : Fin 1 → Fin 3) (y : X) :
    entry ξ (fieldOne F) J y = F y (J 0) := by
  rw [entry_refl]
  exact ofEntries_axis _ y J

theorem entry_fieldTwo (F : X → Form (Form V)) (J : Fin 2 → Fin 3) (y : X) :
    entry ξ (fieldTwo F) J y = F y (J 0) (J 1) := by
  rw [entry_refl]
  exact ofEntries_axis _ y J

namespace CoordinateLeaf

variable (S : CoordinateLeaf)

/-- The covariant derivative of a smooth one-form in Cartesian components. -/
theorem cov_fieldOne {φ : X → Form V} (hφ : ContDiff ℝ ∞ φ) :
    cov S.riem.toSmoothMetric (fieldOne φ) =
      fieldTwo fun x => classicalGradient φ x - S.connection V x (φ x) := by
  refine funext fun x => field_ext fun K => ?_
  have h := (smooth_fieldOne hφ).entry_cov S.riem.toSmoothMetric refl_chart (K 0)
    (fun _ => K 1) (mem_univ x : x ∈ (ξ).target)
  have hK : (Fin.cons (K 0) fun _ => K 1 : Fin 2 → Fin 3) = K :=
    funext fun k => by fin_cases k <;> rfl
  rw [hK, slots_refl, entry_refl] at h
  have hd : fderiv ℝ (entry ξ (fieldOne φ) fun _ => K 1) x (axis (K 0)) =
      classicalGradient φ x (K 0) (K 1) := by
    have he : (entry ξ (fieldOne φ) fun _ => K 1) =
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => V) (K 1)) ∘ φ :=
      funext fun y => entry_fieldOne φ _ y
    rw [he, ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => V) (K 1)).hasFDerivAt.comp x
      (hφ.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl
  rw [hd] at h
  rw [fieldTwo, ofEntries_axis]
  change _ = classicalGradient φ x (K 0) (K 1) - S.connection V x (φ x) (K 0) (K 1)
  rw [← h, connection_apply]
  simp only [entry_fieldOne]
  exact (add_sub_cancel_right _ _).symm

variable [FiniteDimensional ℝ V]

variable (V) in
/-- The components of the weak covariant derivative of a one-form of class `H¹`. -/
def covL : H1 ℝ (Form V) →L[ℝ] L2Field (Form (Form V)) :=
  Elliptic.nextDerivative (ContinuousLinearMap.id ℝ (L2Field (Form V))) -
    (productL2 (ContinuousLinearMap.id ℝ (Form V →L[ℝ] Form (Form V))) (S.connectionB V)).comp
      (Elliptic.previousSlot (ContinuousLinearMap.id ℝ (L2Field (Form V))))

theorem covL_ae (F : H1 ℝ (Form V)) : ⇑(S.covL V F) =ᵐ[volume] fun x =>
    F.gradient x - S.connection V x (F.value x) := by
  have h := productL2_ae (ContinuousLinearMap.id ℝ (Form V →L[ℝ] Form (Form V)))
    (S.connectionB V) F.value
  filter_upwards [Lp.coeFn_sub F.gradient (productL2 (ContinuousLinearMap.id ℝ
    (Form V →L[ℝ] Form (Form V))) (S.connectionB V) F.value), h] with x hx hx'
  exact hx.trans (congrArg (F.gradient x - ·) hx')

theorem covL_error (F : H1 ℝ (Form V)) :
    ‖S.covL V F - F.gradient‖ ≤ 27 * S.bound * ‖F.value‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (S.covL V F) F.gradient, S.covL_ae F] with x hx hx'
  rw [hx, Pi.sub_apply, hx', sub_sub_cancel_left, norm_neg]
  exact (S.connection V x).le_of_opNorm_le (S.connection_norm_le x) _

omit [FiniteDimensional ℝ V] in
/-- Convergence of coordinate classes gives convergence of the arrays on the leaf. -/
theorem tendsto_slots {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {i : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (ι : A →ₗᵢ[ℝ] Slots i V) {T : Lp A p (volume : Measure X)}
    {T' : ℕ → Lp A p (volume : Measure X)} (h : Tendsto T' atTop (𝓝 T)) :
    MemLp (ι ∘ T) p (volumeMeasure S.riem) ∧
      Tendsto (fun n => eLpNorm (ι ∘ T' n - ι ∘ T) p (volumeMeasure S.riem)) atTop (𝓝 0) := by
  have hv := (volume_comparison S.riem S.one_le S.comparable).1
  refine ⟨(ι.toContinuousLinearMap.comp_memLp' (Lp.memLp T)).of_measure_le_smul
    ENNReal.ofReal_ne_top hv, ?_⟩
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' T' T).mp h
  have hs := ENNReal.Tendsto.const_mul
    (a := ENNReal.ofReal (S.ratio ^ (3/2:ℝ)) ^ (1 / p).toReal) ht
    (.inr (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top))
  rw [mul_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le)
    fun n => ?_
  have he : eLpNorm (ι ∘ T' n - ι ∘ T) p volume = eLpNorm (⇑(T' n) - ⇑T) p volume :=
    eLpNorm_congr_norm_ae (.of_forall fun x => by
      rw [Pi.sub_apply, Pi.sub_apply, Function.comp_apply, Function.comp_apply, ← map_sub,
        ι.norm_map])
  refine (eLpNorm_mono_measure _ hv).trans ((eLpNorm_smul_measure_le _ _ _ _).trans ?_)
  rw [he, smul_eq_mul]

/-- The coordinate formula is the weak covariant derivative in every chart. -/
theorem weakCov (F : H1 ℝ (Form V)) :
    WeakCov S.g (fieldOne F.value) (fieldTwo (S.covL V F)) := by
  obtain ⟨φ, hφ, hc, ht⟩ := testH_dense F
  have ha (n : ℕ) := testH_ae (hφ n) (hc n)
  have hw (n : ℕ) : WeakCov S.g (fieldOne (testH (hφ n) (hc n)).value)
      (fieldTwo (S.covL V (testH (hφ n) (hc n)))) := by
    have h := (smooth_fieldOne (hφ n)).weak S.riem.toSmoothMetric
    rw [S.cov_fieldOne (hφ n)] at h
    refine h.congr S.riem ((ae_density S.riem).mpr (fieldOne_congr (ha n).1.symm))
      ((ae_density S.riem).mpr (fieldTwo_congr ?_))
    filter_upwards [S.covL_ae (testH (hφ n) (hc n)), (ha n).1, (ha n).2] with x h₀ h₁ h₂
    rw [h₀, h₁, h₂]
  have l₁ : Tendsto (fun n => (testH (hφ n) (hc n)).value) atTop (𝓝 F.value) :=
    ((Elliptic.previousSlot (ContinuousLinearMap.id ℝ (L2Field (Form V)))).continuous.tendsto
      F).comp ht
  have l₂ : Tendsto (fun n => S.covL V (testH (hφ n) (hc n))) atTop (𝓝 (S.covL V F)) :=
    ((S.covL V).continuous.tendsto F).comp ht
  have h₁ := S.tendsto_slots (p := 2) (slotsOne V) l₁
  have h₂ := S.tendsto_slots (p := 2) (slotsTwo V) l₂
  have hm₁ (n : ℕ) := (S.tendsto_slots (p := 2) (slotsOne V)
    (tendsto_const_nhds (x := (testH (hφ n) (hc n)).value))).1
  have hm₂ (n : ℕ) := (S.tendsto_slots (p := 2) (slotsTwo V)
    (tendsto_const_nhds (x := S.covL V (testH (hφ n) (hc n))))).1
  refine WeakCov.closed S.riem le_rfl le_rfl hw ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [slotArray_one] using hm₁
  · simpa only [slotArray_two] using hm₂
  · simpa only [slotArray_one] using h₁.1
  · simpa only [slotArray_two] using h₂.1
  · simpa only [slotArray_one] using h₁.2
  · simpa only [slotArray_two] using h₂.2

/-- Every coordinate class of one-forms belongs to `H¹_ext(g;V)`. -/
theorem isH1 (F : H1 ℝ (Form V)) :
    IsH1 S.riem (fieldOne F.value) (fieldTwo (S.covL V F)) :=
  ⟨S.one_mem _, S.two_mem _, S.weakCov F⟩

/-- Every class of `H¹_ext(g;V)` is a coordinate class. -/
theorem exists_form {U : Field X V 1} {W : Field X V 2} (h : IsH1 S.riem U W) :
    ∃ F : H1 ℝ (Form V), (∀ᵐ x, U x = fieldOne F.value x) ∧
      ∀ᵐ x, W x = fieldTwo (S.covL V F) x := by
  have hU := memLp_piLp_iff.mp (S.array_of_mem one_le_two h.value)
  have hW := memLp_piLp_iff.mp (S.array_of_mem one_le_two h.derivative)
  let f : X → Form V := fun x => WithLp.toLp 2 fun j => slotArray U x fun _ => j
  let D : X → Form (Form V) := fun x => WithLp.toLp 2 fun i => WithLp.toLp 2 fun j =>
    slotArray W x ![i,j]
  have hf : MemLp f 2 := memLp_piLp_iff.mpr fun j => hU fun _ => j
  have hD : MemLp D 2 := memLp_piLp_iff.mpr fun i => memLp_piLp_iff.mpr fun j => hW ![i,j]
  have hG : MemLp (fun x => D x + S.connection V x (f x)) 2 := by
    refine hD.add (hf.of_le_mul (c := 27 * S.bound) ?_ (.of_forall fun x =>
      (S.connection V x).le_of_opNorm_le (S.connection_norm_le x) _))
    exact (ContinuousLinearMap.id ℝ (Form V →L[ℝ] Form (Form V))).aestronglyMeasurable_comp₂
      S.connection_continuous.aestronglyMeasurable hf.1
  have hw : WeakGradient ⊤ f fun x => D x + S.connection V x (f x) := by
    refine weakGradient_components fun i j => ?_
    have hh := h.weak ξ refl_chart i fun _ => j
    simp only [slots_refl] at hh
    refine (hh.congr (.of_eq ?_) (.of_eq ?_) : HasWeakDeriv volume ⊤ [axis i] _ _)
    · exact funext fun y => entry_refl U _ y
    · funext y
      change _ = D y i j + S.connection V y (f y) i j
      rw [connection_apply, entry_refl]
      refine congrArg₂ (· + ·) (congrArg (W y) ?_) (Finset.sum_congr rfl fun a _ => ?_)
      · funext k
        fin_cases k <;> rfl
      · rw [entry_refl]
        rfl
  obtain ⟨h₁, h₂⟩ := H1.ofWeak_ae ℝ hf hG hw
  refine ⟨H1.ofWeak ℝ hf hG hw, ?_, ?_⟩
  · filter_upwards [h₁] with x hx
    refine field_ext fun K => ?_
    rw [fieldOne, ofEntries_axis, hx]
    refine congrArg (U x) (funext fun k => ?_)
    rw [Fin.fin_one_eq_zero k]
    rfl
  · filter_upwards [h₁, h₂, S.covL_ae (H1.ofWeak ℝ hf hG hw)] with x hx hx' hc
    refine field_ext fun K => ?_
    rw [fieldTwo, ofEntries_axis, hc, hx, hx', add_sub_cancel_right]
    refine congrArg (W x) (funext fun k => ?_)
    fin_cases k <;> rfl

/-- The representing class is unique. -/
theorem form_unique {F G : H1 ℝ (Form V)} (h : ∀ᵐ x, fieldOne F.value x = fieldOne G.value x) :
    F = G := by
  refine H1.ext (Lp.ext ?_)
  filter_upwards [h] with x hx
  refine PiLp.ext fun j => ?_
  have := congrArg (fun T => T (tupleAxis fun _ : Fin 1 => j)) hx
  simp only [fieldOne, ofEntries_axis] at this
  exact this

variable (V) in
/-- The norm of `H¹_ext(g;V)` on the coordinate class. -/
def normH : EquivalentNorm (H1 ℝ (Form V)) where
  size F := normH1 S.riem (fieldOne F.value) (fieldTwo (S.covL V F))
  add_le F G := by
    have h₁ := (S.normOne V).add_le F.value G.value
    have h₂ := (S.normTwo V).add_le (S.covL V F) (S.covL V G)
    rw [← map_add] at h₂
    exact (add_le_add h₁ h₂).trans_eq (add_add_add_comm _ _ _ _)
  smul c F := by
    have h₁ := (S.normOne V).smul c F.value
    have h₂ := (S.normTwo V).smul c (S.covL V F)
    rw [← map_smul] at h₂
    exact (congrArg₂ (· + ·) h₁ h₂).trans (mul_add _ _ _).symm
  const := (1 + 27 * S.bound) * S.costs
  one_le := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) S.bound_nonneg)) S.one_le_costs
  lower F := by
    have hb := mul_nonneg (by norm_num : (0:ℝ) ≤ 27) S.bound_nonneg
    have h₁ := (S.normOne V).lower F.value
    have h₂ := (S.normTwo V).lower (S.covL V F)
    have h₃ := norm_sub_norm_le F.gradient (S.covL V F)
    rw [norm_sub_rev] at h₃
    have h₄ := S.covL_error F
    have hc : 0 ≤ S.costs := zero_le_one.trans S.one_le_costs
    have h₅ := mul_le_mul_of_nonneg_left h₁ hb
    have h₆ : 0 ≤ 27 * S.bound * (S.costs * (S.normTwo V).size (S.covL V F)) :=
      mul_nonneg hb (mul_nonneg hc ((S.normTwo V).nonneg _))
    rw [H1.norm_eq]
    change _ ≤ (1 + 27 * S.bound) * S.costs * ((S.normOne V).size F.value +
      (S.normTwo V).size (S.covL V F))
    change ‖F.value‖ ≤ S.costs * _ at h₁
    change ‖S.covL V F‖ ≤ S.costs * _ at h₂
    change 27 * S.bound * ‖F.value‖ ≤ 27 * S.bound * (S.costs * _) at h₅
    linarith
  upper F := by
    have hb := mul_nonneg (by norm_num : (0:ℝ) ≤ 27) S.bound_nonneg
    have h₁ := (S.normOne V).upper F.value
    have h₂ := (S.normTwo V).upper (S.covL V F)
    have h₃ := norm_le_norm_add_norm_sub' (S.covL V F) F.gradient
    have h₄ := S.covL_error F
    have hc : 0 ≤ S.costs := zero_le_one.trans S.one_le_costs
    rw [H1.norm_eq]
    change (S.normOne V).size F.value + (S.normTwo V).size (S.covL V F) ≤ _
    change _ ≤ S.costs * ‖F.value‖ at h₁
    change _ ≤ S.costs * ‖S.covL V F‖ at h₂
    have h₅ := mul_le_mul_of_nonneg_left (h₃.trans (add_le_add_right h₄ _)) hc
    have h₆ : 0 ≤ 27 * S.bound * (S.costs * ‖F.gradient‖) :=
      mul_nonneg hb (mul_nonneg hc (norm_nonneg _))
    nlinarith

theorem normH_size (F : H1 ℝ (Form V)) : (S.normH V).size F =
    size S.riem 2 (fieldOne F.value) + size S.riem 2 (fieldTwo (S.covL V F)) := rfl

/-- The norm of any representative is the norm of the coordinate class. -/
theorem normH_eq {U : Field X V 1} {W : Field X V 2} {F : H1 ℝ (Form V)}
    (h₁ : ∀ᵐ x, U x = fieldOne F.value x) (h₂ : ∀ᵐ x, W x = fieldTwo (S.covL V F) x) :
    normH1 S.riem U W = (S.normH V).size F :=
  congrArg₂ (· + ·) (S.size_congr 2 h₁) (S.size_congr 2 h₂)

end CoordinateLeaf
end Curvature.Coulomb
