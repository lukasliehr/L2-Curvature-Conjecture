import Curvature.Restart.Completed.Background.Integration
import Curvature.Restart.Completed.Spaces.Graph
import Curvature.TransportCap.Squares
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Joint representatives of curves of classes

For `st:fd160-1:forcing-norms`. A measurable curve of classes on `ℝ³` over `[a,b]` has a Borel
representative on `ℝ × ℝ³`, which is unique up to product null sets. For curves in `Ḣ¹` the
positions are multiplied by a positive weight in `L³`, which gives a bounded map into `L²`, and
divided by it afterwards. The gradient has a representative as well, and it is the weak spatial
derivative by Fubini. Restriction to a set of finite volume is bounded into `L¹(I;L²(B))`.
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

/-- Lebesgue measure on `[a,b]`. -/
abbrev stripTime (a b : ℝ) : Measure ℝ := volume.restrict (Icc a b)

/-- The forcing space `𝓕₀ = L¹(I;L²(dx))`. -/
abbrev SumForcing (a b : ℝ) := Lp (Square ℂ) 1 (stripTime a b)

/-- The forcing space `𝓕_* = L²(I;Ḣ¹)`. -/
abbrev HomForcing (a b : ℝ) := Lp HomOne 2 (stripTime a b)

/-- The forcing space `𝓕₂ = L²(I;L²(dx))`. -/
abbrev SquareForcing (a b : ℝ) := Lp (Square ℂ) 2 (stripTime a b)

section Representatives

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- A Borel function on `ℝ × ℝ³` whose time slices are the given classes for almost every time
of `[a,b]`. -/
structure Joint (a b : ℝ) (F : ℝ → Space → E) (f : ℝ × Space → E) : Prop where
  measurable : Measurable f
  slices : ∀ᵐ t ∂stripTime a b, (fun x => f (t,x)) =ᵐ[volume] F t

variable {F G : ℝ → Space → E} {f g : ℝ × Space → E}

omit [NormedAddCommGroup E] in
theorem Joint.congr (hf : Joint a b F f) (h : ∀ᵐ t ∂stripTime a b, F t =ᵐ[volume] G t) :
    Joint a b G f :=
  ⟨hf.measurable,by filter_upwards [hf.slices,h] with t h₁ h₂ using h₁.trans h₂⟩

variable [BorelSpace E] [SecondCountableTopology E]

/-- Two joint representatives agree up to a product null set. -/
theorem Joint.unique (hf : Joint a b F f) (hg : Joint a b F g) :
    f =ᵐ[(stripTime a b).prod volume] g := by
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf.measurable hg.measurable)).mpr ?_
  filter_upwards [hf.slices,hg.slices] with t h₁ h₂ using h₁.trans h₂.symm

theorem Joint.sub (hf : Joint a b F f) (hg : Joint a b G g) :
    Joint a b (fun t => F t - G t) (f - g) :=
  ⟨hf.measurable.sub hg.measurable,by
    filter_upwards [hf.slices,hg.slices] with t h₁ h₂ using h₁.sub h₂⟩

theorem Joint.add (hf : Joint a b F f) (hg : Joint a b G g) :
    Joint a b (fun t => F t + G t) (f + g) :=
  ⟨hf.measurable.add hg.measurable,by
    filter_upwards [hf.slices,hg.slices] with t h₁ h₂ using h₁.add h₂⟩

/-- A measurable curve of square integrable classes has a joint representative. -/
theorem joint_square [CompleteSpace E] {F : ℝ → Square E}
    (hF : AEStronglyMeasurable F (stripTime a b)) : ∃ f, Joint a b (fun t => F t) f := by
  letI := Restart.Completed.Background.separable_slices 3
  obtain ⟨f,hm,hf⟩ := Fourier.ProductL2.joint_ae hF
  exact ⟨f,hm.measurable,hf⟩

omit [SecondCountableTopology E] in
/-- The square norm on a product is the iterated one. -/
theorem square_prod (hf : Measurable f) (μ : Measure ℝ) (ν : Measure Space) [SFinite ν] :
    eLpNorm f 2 (μ.prod ν) ^ 2 = ∫⁻ t, eLpNorm (fun x => f (t,x)) 2 ν ^ 2 ∂μ := by
  simp only [square_norm]
  exact lintegral_prod _ (hf.enorm.pow_const 2).aemeasurable

omit [SecondCountableTopology E] in
/-- A bound of the slices gives a bound on the product. -/
theorem square_prod_le {X : Type*} [NormedAddCommGroup X] {U : ℝ → X} (hf : Measurable f)
    {μ : Measure ℝ} {ν : Measure Space} [SFinite ν] {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ᵐ t ∂μ, eLpNorm (fun x => f (t,x)) 2 ν ≤ c * ‖U t‖ₑ) :
    eLpNorm f 2 (μ.prod ν) ≤ c * eLpNorm U 2 μ := by
  refine (ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero).mp ?_
  rw [square_prod hf,mul_pow,square_norm,← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc)]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with t ht
  rw [← mul_pow]
  exact pow_le_pow_left' ht 2

omit [SecondCountableTopology E] in
/-- For square integrable curves the norm of the joint representative is the Bochner norm. -/
theorem Joint.norm_eq {F : ℝ → Square E} (hf : Joint a b (fun t => F t) f) :
    eLpNorm f 2 ((stripTime a b).prod volume) = eLpNorm F 2 (stripTime a b) := by
  have h (x y : ℝ≥0∞) (h : x ^ 2 = y ^ 2) : x = y :=
    le_antisymm ((ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero).mp h.le)
      ((ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero).mp h.ge)
  refine h _ _ ?_
  rw [square_prod hf.measurable,square_norm]
  refine lintegral_congr_ae ?_
  filter_upwards [hf.slices] with t ht
  rw [eLpNorm_congr_ae ht,Lp.enorm_def]

end Representatives

section Weight

/-- A positive weight in `L³(ℝ³)`. -/
def decay (x : Space) : ℝ := (1 + ‖x‖) ^ (-2:ℝ)

theorem decay_pos (x : Space) : 0 < decay x := Real.rpow_pos_of_pos (by positivity) _

theorem decay_continuous : Continuous decay :=
  (continuous_const.add continuous_norm).rpow_const fun x =>
    .inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)).ne'

theorem decay_mem : MemLp (fun x => (decay x : ℂ)) 3 volume := by
  refine (integrable_norm_rpow_iff (Complex.continuous_ofReal.comp
    decay_continuous).aestronglyMeasurable (by norm_num) (by norm_num)).mp ?_
  have h := integrable_one_add_norm (E := Space) (μ := volume) (r := 6) (by simp; norm_num)
  refine h.congr (.of_forall fun x => ?_)
  change _ = ‖((decay x : ℝ) : ℂ)‖ ^ _
  rw [Complex.norm_real,Real.norm_of_nonneg (decay_pos x).le,decay,
    ← Real.rpow_mul (by positivity),ENNReal.toReal_ofNat]
  norm_num

theorem triple : ENNReal.HolderTriple 3 6 2 :=
  ⟨by rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),ENNReal.toReal_add (by simp)
    (by simp)]; norm_num⟩

/-- Multiplication by the weight as a bounded map `L⁶ → L²`. -/
def weigh : L6 ℂ →L[ℂ] Square ℂ :=
  haveI := triple
  haveI : Fact ((1:ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  (ContinuousLinearMap.lsmul ℂ ℂ).holderL volume 3 6 2 decay_mem.toLp

theorem weigh_ae (f : L6 ℂ) : weigh f =ᵐ[volume] fun x => (decay x : ℂ) * f x := by
  haveI := triple
  haveI : Fact ((1:ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (r := 2) decay_mem.toLp f,
    decay_mem.coeFn_toLp] with x hx hy
  exact hx.trans (congrArg (· * f x) hy)

variable {a b : ℝ}

/-- A measurable curve in `Ḣ¹` has a joint representative of its positions. -/
theorem joint_value {F : ℝ → HomOne} (hF : AEStronglyMeasurable F (stripTime a b)) :
    ∃ f, Joint a b (fun t => (F t).value) f := by
  obtain ⟨h,hh⟩ := joint_square ((weigh.comp valueL).continuous.comp_aestronglyMeasurable hF)
  have hd : Measurable fun z : ℝ × Space => ((decay z.2 : ℝ) : ℂ)⁻¹ :=
    ((Complex.continuous_ofReal.comp decay_continuous).measurable.comp measurable_snd).inv
  refine ⟨fun z => ((decay z.2 : ℝ) : ℂ)⁻¹ * h z,hd.mul hh.measurable,?_⟩
  filter_upwards [hh.slices] with t ht
  filter_upwards [ht,weigh_ae (valueL (F t))] with x hx hy
  have h₀ : ((decay x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (decay_pos x).ne'
  have hv : (valueL (F t) : Space → ℂ) x = (F t).value x := by rw [valueL_apply]
  change ((decay x : ℝ) : ℂ)⁻¹ * h (t,x) = _
  rw [hx]
  change _ * (weigh (valueL (F t)) : Space → ℂ) x = _
  rw [hy,inv_mul_cancel_left₀ h₀,hv]

/-- A measurable curve in `Ḣ¹` has a joint representative of its gradients. -/
theorem joint_gradient {F : ℝ → HomOne} (hF : AEStronglyMeasurable F (stripTime a b)) :
    ∃ P : ℝ × Space → Gradient 3 ℂ, Joint a b (fun t => (F t).gradient) P :=
  joint_square (gradientL.continuous.comp_aestronglyMeasurable hF)

end Weight

section Inclusion

variable {X E : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The inclusion `L^q ⊆ L^p` over a finite measure. -/
def lower (h : p ≤ q) : Lp E q μ →L[ℂ] Lp E p μ :=
  LinearMap.mkContinuous
    { toFun := fun f => ((Lp.memLp f).mono_exponent h).toLp f
      map_add' := fun f g => Lp.ext (by
        filter_upwards [((Lp.memLp (f + g)).mono_exponent h).coeFn_toLp,Lp.coeFn_add f g,
          ((Lp.memLp f).mono_exponent h).coeFn_toLp,((Lp.memLp g).mono_exponent h).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp f).mono_exponent h).toLp f)
            (((Lp.memLp g).mono_exponent h).toLp g)] with x h₁ h₂ h₃ h₄ h₅
        rw [h₁,h₂,h₅,Pi.add_apply,Pi.add_apply,h₃,h₄])
      map_smul' := fun c f => Lp.ext (by
        filter_upwards [((Lp.memLp (c • f)).mono_exponent h).coeFn_toLp,Lp.coeFn_smul c f,
          ((Lp.memLp f).mono_exponent h).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp f).mono_exponent h).toLp f)] with x h₁ h₂ h₃ h₄
        rw [h₁,h₂,RingHom.id_apply,h₄,Pi.smul_apply,Pi.smul_apply,h₃]) }
    (μ univ ^ (1 / p.toReal - 1 / q.toReal)).toReal fun f => by
      change ‖((Lp.memLp f).mono_exponent h).toLp f‖ ≤ _
      rw [Lp.norm_toLp,Lp.norm_def,mul_comm,← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top _) ?_)
        (eLpNorm_le_eLpNorm_mul_rpow_measure_univ h (Lp.aestronglyMeasurable f))
      refine ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr ?_) (measure_ne_top _ _)
      rcases eq_or_ne q ⊤ with rfl | hq
      · rw [ENNReal.toReal_top,div_zero]
        positivity
      · exact one_div_le_one_div_of_le (ENNReal.toReal_pos (zero_lt_one.trans_le
          (Fact.out : 1 ≤ p)).ne' (h.trans_lt hq.lt_top).ne) (ENNReal.toReal_mono hq h)

variable {μ}

theorem lower_ae (h : p ≤ q) (f : Lp E q μ) : lower μ h f =ᵐ[μ] f :=
  ((Lp.memLp f).mono_exponent h).coeFn_toLp

theorem norm_lower_le (h : p ≤ q) : ‖(lower μ h : Lp E q μ →L[ℂ] Lp E p μ)‖ ≤
    (μ univ ^ (1 / p.toReal - 1 / q.toReal)).toReal :=
  LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

end Inclusion
end Curvature.ProductSlab
