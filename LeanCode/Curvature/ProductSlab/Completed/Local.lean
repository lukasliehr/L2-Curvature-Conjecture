import Curvature.ProductSlab.Completed.Joint

/-!
# Local bounds and the weak gradient of a forcing term

For `st:fd160-1:forcing-norms`. On a set B of finite volume Hölder with `1/2 = 1/3 + 1/6` and the
Sobolev inequality bound the restriction of `Ḣ¹` to `L²(B)` by `|B|^{1/3} 4/√3`. With Hölder in
time the three forcing spaces map continuously into `L¹(I;L²(B))`. The joint representatives of a
curve in `L²(I;Ḣ¹)` and of its gradient are locally integrable, and testing on almost every slice
gives the spatial distributional derivative.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Curvature.Sobolev.Homogeneous
noncomputable section

namespace Curvature.ProductSlab

open Angular (Space)
open Restart.Completed (HomOne Square gradientL valueL valueL_apply gradientL_apply)
open _root_.Curvature.Sobolev (HasWeakDeriv testD testD_cons testD_nil axis Gradient S₃ S₃_pos
  integrable_test_smul)
open _root_.Curvature.Sobolev.Homogeneous (DotH1 L6)
open TransportCap (square_norm)

section Restriction

/-- A bounded map of the slices, followed by the inclusion `L²(I) ⊆ L¹(I)`. -/
def timeMap {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] (T : X →L[ℂ] Y) (a b : ℝ) :
    Lp X 2 (stripTime a b) →L[ℂ] Lp Y 1 (stripTime a b) :=
  (lower (stripTime a b) one_le_two).comp (T.compLpL 2 (stripTime a b))

theorem timeMap_ae {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] (T : X →L[ℂ] Y) {a b : ℝ} (F : Lp X 2 (stripTime a b)) :
    ∀ᵐ t ∂stripTime a b, timeMap T a b F t = T (F t) := by
  filter_upwards [lower_ae one_le_two (T.compLpL 2 (stripTime a b) F),
    ContinuousLinearMap.coeFn_compLpL T F] with t h₁ h₂
  exact h₁.trans h₂

theorem timeMap_norm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (T : X →L[ℂ] Y) {a b : ℝ} (hab : a ≤ b) :
    ‖timeMap T a b‖ ≤ (b - a) ^ (1/2:ℝ) * ‖T‖ := by
  have h : ‖(lower (stripTime a b) one_le_two :
      Lp Y 2 (stripTime a b) →L[ℂ] Lp Y 1 (stripTime a b))‖ ≤ (b - a) ^ (1/2:ℝ) := by
    refine (norm_lower_le _).trans_eq ?_
    rw [Measure.restrict_apply_univ,Real.volume_Icc,← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    norm_num
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h
    (ContinuousLinearMap.norm_compLpL_le T) (norm_nonneg _)
      (Real.rpow_nonneg (sub_nonneg.mpr hab) _))

variable (B : Set Space)

/-- The restriction `L²(dx) → L²(B)`. -/
def squareLocal : Square ℂ →L[ℂ] Lp ℂ 2 (volume.restrict B) :=
  LpToLpRestrictCLM Space ℂ ℂ volume 2 B

/-- The restriction `Ḣ¹ → L²(B)`. -/
def homLocal [IsFiniteMeasure (volume.restrict B)] : HomOne →L[ℂ] Lp ℂ 2 (volume.restrict B) :=
  (lower (volume.restrict B) (show (2:ℝ≥0∞) ≤ 6 by norm_num)).comp
    ((LpToLpRestrictCLM Space ℂ ℂ volume 6 B).comp valueL)

variable {B}

theorem squareLocal_ae (u : Square ℂ) : squareLocal B u =ᵐ[volume.restrict B] u :=
  LpToLpRestrictCLM_coeFn ℂ B u

theorem squareLocal_norm : ‖squareLocal B‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]
    exact norm_Lp_toLp_restrict_le B u

variable [IsFiniteMeasure (volume.restrict B)]

theorem homLocal_ae (u : HomOne) : homLocal B u =ᵐ[volume.restrict B] u.value := by
  have h := (lower_ae (show (2:ℝ≥0∞) ≤ 6 by norm_num) (LpToLpRestrictCLM Space ℂ ℂ volume 6 B
    (valueL u))).trans (LpToLpRestrictCLM_coeFn ℂ B (valueL u))
  have he : (valueL u : Space → ℂ) = u.value := by rw [valueL_apply]
  exact h.trans (.of_eq he)

/-- The bound `‖1_B f‖₂ ≤ |B|^{1/3} (4/√3) ‖D_xf‖₂`. -/
theorem homLocal_norm : ‖homLocal B‖ ≤ (volume B).toReal ^ (1/3:ℝ) * (4 / √3) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  let T : Lp ℂ 6 (volume.restrict B) →L[ℂ] Lp ℂ 2 (volume.restrict B) :=
    lower (volume.restrict B) (show (2:ℝ≥0∞) ≤ 6 by norm_num)
  have h₁ : ‖T‖ ≤ (volume B).toReal ^ (1/3:ℝ) := by
    refine (norm_lower_le _).trans_eq ?_
    rw [Measure.restrict_apply_univ,← ENNReal.toReal_rpow]
    norm_num
  have h₂ : ‖LpToLpRestrictCLM Space ℂ ℂ volume 6 B (valueL u)‖ ≤ 4 / √3 * ‖u‖ := by
    refine (norm_Lp_toLp_restrict_le B (valueL u)).trans ?_
    rw [valueL_apply]
    exact u.value_bound
  refine (T.le_opNorm (LpToLpRestrictCLM Space ℂ ℂ volume 6 B (valueL u))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)

variable (B) (a b : ℝ)

omit [IsFiniteMeasure (volume.restrict B)] in
/-- `𝓕₀ → L¹(I;L²(B))`. -/
def sumRestrict : SumForcing a b →L[ℂ] Lp (Lp ℂ 2 (volume.restrict B)) 1 (stripTime a b) :=
  (squareLocal B).compLpL 1 (stripTime a b)

/-- `𝓕_* → L¹(I;L²(B))`. -/
def homRestrict : HomForcing a b →L[ℂ] Lp (Lp ℂ 2 (volume.restrict B)) 1 (stripTime a b) :=
  timeMap (homLocal B) a b

omit [IsFiniteMeasure (volume.restrict B)] in
/-- `𝓕₂ → L¹(I;L²(B))`. -/
def squareRestrict : SquareForcing a b →L[ℂ] Lp (Lp ℂ 2 (volume.restrict B)) 1 (stripTime a b) :=
  timeMap (squareLocal B) a b

variable {a b}

/-- The three maps restrict the slices, with factors `1`, `|I|^{1/2}|B|^{1/3}4/√3`, `|I|^{1/2}`. -/
theorem local_bounds (hab : a ≤ b) :
    (‖sumRestrict B a b‖ ≤ 1 ∧ ∀ F, ∀ᵐ t ∂stripTime a b,
      (sumRestrict B a b F t : Space → ℂ) =ᵐ[volume.restrict B] F t) ∧
    (‖homRestrict B a b‖ ≤ (b - a) ^ (1/2:ℝ) * ((volume B).toReal ^ (1/3:ℝ) * (4 / √3)) ∧
      ∀ F, ∀ᵐ t ∂stripTime a b,
        (homRestrict B a b F t : Space → ℂ) =ᵐ[volume.restrict B] (F t).value) ∧
    (‖squareRestrict B a b‖ ≤ (b - a) ^ (1/2:ℝ) ∧ ∀ F, ∀ᵐ t ∂stripTime a b,
      (squareRestrict B a b F t : Space → ℂ) =ᵐ[volume.restrict B] F t) := by
  have hba : 0 ≤ (b - a) ^ (1/2:ℝ) := Real.rpow_nonneg (sub_nonneg.mpr hab) _
  refine ⟨⟨(ContinuousLinearMap.norm_compLpL_le (squareLocal B)).trans squareLocal_norm,
    fun F => ?_⟩,⟨(timeMap_norm (homLocal B) hab).trans
      (mul_le_mul_of_nonneg_left homLocal_norm hba),fun F => ?_⟩,
    ⟨(timeMap_norm (squareLocal B) hab).trans ((mul_le_mul_of_nonneg_left squareLocal_norm
      hba).trans_eq (mul_one _)),fun F => ?_⟩⟩
  · filter_upwards [ContinuousLinearMap.coeFn_compLpL (squareLocal B) F] with t ht
    exact (EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 2 (volume.restrict B) => (u : Space → ℂ))
      ht)).trans (squareLocal_ae _)
  · filter_upwards [timeMap_ae (homLocal B) F] with t ht
    exact (EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 2 (volume.restrict B) => (u : Space → ℂ))
      ht)).trans (homLocal_ae _)
  · filter_upwards [timeMap_ae (squareLocal B) F] with t ht
    exact (EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 2 (volume.restrict B) => (u : Space → ℂ))
      ht)).trans (squareLocal_ae _)

end Restriction

section Weak

variable {a b : ℝ} {F : ℝ → HomOne} {f : ℝ × Space → ℂ} {P : ℝ × Space → Gradient 3 ℂ}

/-- The displayed local bound: `‖F‖_{L²(I×B)} ≤ |B|^{1/3}(4/√3)‖F‖_{L²(I;Ḣ¹)}`. -/
theorem Joint.local_square (hf : Joint a b (fun t => (F t).value) f) (B : Set Space)
    [IsFiniteMeasure (volume.restrict B)] :
    eLpNorm f 2 ((stripTime a b).prod (volume.restrict B)) ≤
      ENNReal.ofReal ((volume B).toReal ^ (1/3:ℝ) * (4 / √3)) * eLpNorm F 2 (stripTime a b) := by
  refine square_prod_le hf.measurable ENNReal.ofReal_ne_top ?_
  filter_upwards [hf.slices] with t ht
  have he : (fun x => f (t,x)) =ᵐ[volume.restrict B] homLocal B (F t) :=
    EventuallyEq.trans (ae_restrict_of_ae ht) (homLocal_ae (F t)).symm
  rw [eLpNorm_congr_ae he,← Lp.enorm_def,← ofReal_norm,← ofReal_norm,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((homLocal B).le_of_opNorm_le homLocal_norm (F t))

/-- The open strip `(a,b) × ℝ³`. -/
def openStrip (a b : ℝ) : Opens (ℝ × Space) := ⟨Ioo a b ×ˢ univ,isOpen_Ioo.prod isOpen_univ⟩

theorem openStrip_subset : (openStrip a b : Set (ℝ × Space)) ⊆ Icc a b ×ˢ univ :=
  prod_mono Ioo_subset_Icc_self subset_rfl

theorem strip_measure (B : Set Space) : (volume : Measure (ℝ × Space)).restrict (Icc a b ×ˢ B) =
    (stripTime a b).prod (volume.restrict B) := by
  rw [Measure.volume_eq_prod,← Measure.prod_restrict]

/-- Square integrability over all bounded cylinders gives local integrability on the strip. -/
theorem strip_integrable {E : Type*} [NormedAddCommGroup E] {f : ℝ × Space → E}
    (h : ∀ R : ℝ, MemLp f 2 ((stripTime a b).prod (volume.restrict (Metric.ball 0 R)))) :
    LocallyIntegrableOn f (Icc a b ×ˢ univ) volume := by
  intro z _
  refine ⟨Icc a b ×ˢ Metric.ball 0 (‖z.2‖ + 1),?_,?_⟩
  · refine mem_nhdsWithin.mpr ⟨univ ×ˢ Metric.ball 0 (‖z.2‖ + 1),isOpen_univ.prod
      Metric.isOpen_ball,⟨mem_univ _,by simp⟩,fun w hw => ⟨hw.2.1,hw.1.2⟩⟩
  · haveI : IsFiniteMeasure ((volume : Measure Space).restrict (Metric.ball 0 (‖z.2‖ + 1))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    rw [IntegrableOn,strip_measure]
    exact (h _).integrable one_le_two

/-- The time slice of a test. -/
def sliceTest {O : Opens (ℝ × Space)} (φ : 𝓓(O, ℝ)) (t : ℝ) : 𝓓((⊤ : Opens Space), ℝ) :=
  ⟨fun x => φ (t,x),φ.contDiff.comp (contDiff_const.prodMk contDiff_id),
    HasCompactSupport.intro (φ.hasCompactSupport.isCompact.image continuous_snd) fun _ hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx ⟨_,h,rfl⟩,subset_univ _⟩

theorem sliceTest_deriv {O : Opens (ℝ × Space)} (φ : 𝓓(O, ℝ)) (t : ℝ) (v x : Space) :
    testD [v] (sliceTest φ t) x = testD [((0:ℝ),v)] φ (t,x) := by
  rw [testD_cons,testD_cons,testD_nil,testD_nil]
  have h := ((φ.contDiff.differentiable (by simp) (t,x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)).fderiv
  exact congrArg (fun L : Space →L[ℝ] ℝ => L v) h

/-- Test integrals on the open strip are iterated integrals. -/
theorem strip_fubini {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × Space → E}
    (hf : LocallyIntegrableOn f (Icc a b ×ˢ univ) volume) (φ : 𝓓(openStrip a b, ℝ)) :
    ∫ z, φ z • f z = ∫ t, (∫ x, φ (t,x) • f (t,x)) ∂stripTime a b := by
  have hi := integrable_test_smul (hf.mono_set openStrip_subset) φ
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  change φ (t,x) • f (t,x) = 0
  rw [image_eq_zero_of_notMem_tsupport fun h => ht (openStrip_subset (φ.tsupport_subset h)).1,
    zero_smul]

/-- The joint gradient gives the spatial distributional derivative of the joint positions. -/
theorem Joint.weak (hF : MemLp F 2 (stripTime a b)) (hf : Joint a b (fun t => (F t).value) f)
    (hP : Joint a b (fun t => (F t).gradient) P) (i : Fin 3) :
    HasWeakDeriv volume (openStrip a b) [((0:ℝ),axis i)] f fun z => P z i := by
  have h₁ : LocallyIntegrableOn f (Icc a b ×ˢ univ) volume := strip_integrable fun R => by
    haveI : IsFiniteMeasure ((volume : Measure Space).restrict (Metric.ball 0 R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    exact ⟨hf.measurable.aestronglyMeasurable,(hf.local_square _).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.2)⟩
  have hP₂ : MemLp P 2 ((stripTime a b).prod volume) := by
    refine ⟨hP.measurable.aestronglyMeasurable,?_⟩
    have h := Joint.norm_eq (F := fun t => (F t).gradient) hP
    rw [h]
    exact (gradientL.toContinuousLinearMap.comp_memLp' hF).2
  have h₂ : LocallyIntegrableOn (fun z => P z i) (Icc a b ×ˢ univ) volume :=
    strip_integrable fun R => (memLp_piLp_iff.mp hP₂ i).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)
  refine ⟨h₁.mono_set openStrip_subset,h₂.mono_set openStrip_subset,fun φ => ?_⟩
  rw [strip_fubini h₂,strip_fubini h₁,List.length_singleton,pow_one,← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [hf.slices,hP.slices] with t ht hs
  have e₁ : ∫ x, φ (t,x) • P (t,x) i = ∫ x, sliceTest φ t x • (F t).gradient x i :=
    integral_congr_ae (by filter_upwards [hs] with x hx; rw [hx]; rfl)
  have e₂ : ∫ x, testD [((0:ℝ),axis i)] φ (t,x) • f (t,x) =
      ∫ x, testD [axis i] (sliceTest φ t) x • (F t).value x :=
    integral_congr_ae (by filter_upwards [ht] with x hx; rw [hx,sliceTest_deriv])
  rw [e₁,e₂,((F t).weak.2 i).equation (sliceTest φ t),List.length_singleton,pow_one]
  rfl

end Weak
end Curvature.ProductSlab
