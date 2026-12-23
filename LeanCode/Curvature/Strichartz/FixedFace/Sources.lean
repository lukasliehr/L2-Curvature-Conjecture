import Curvature.ProductSlab.Completed.ComplexBridge
import Curvature.ProductSlab.MeasureBounds
import Curvature.Restart.Completed.Annular.Extension
import Curvature.Strichartz.FixedFace.Slices

/-!
# The two realizations of a smooth source

Lemma `st:fd149-1:sources`. A function on `[0,S] × ℝ³` that is smooth by local extension and in
`L²(dV)` has slices which are a path in `L¹(I;L²(dx))`, with the Cauchy-Schwarz bound on every
closed subinterval, including a point. If `dF ∈ L²(dV)` and F is in `L²(dV)` or almost all of its
slices are in `L⁶(dx)`, the slices are a path in `L²(I;Ḣ¹(dx))`. For the measurability of this
path the adjoint of the isometry `D : Ḣ¹(dx) → L²(dx;ℂ³)` is applied to the path of gradients.
-/

open Filter MeasureTheory Module Set TopologicalSpace Manifold IsManifold
open scoped ContDiff Manifold ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strichartz.FixedFace

open Angular (Space)
open Optical.NormalizedPhase.Interval
open ProductSlab (Data Framed Window stripTime SumForcing HomForcing ae_window incl_preserving
  incl_measurable lower lower_ae herm gradLen strip_smooth enorm_square)
open Restart.Completed (HomOne Square arr gradientL gradientL_apply)
open Restart.Completed.Annular (LocallyExtends smoothScalar_iff)
open _root_.Curvature.Sobolev (Gradient axis HasWeakDeriv HasWeakGradient
  hasWeakDeriv_of_contDiffOn)
open _root_.Curvature.Sobolev.Homogeneous (DotH1 h1_l6 exists_representative)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

section Smooth

variable {S : ℝ} {W : Window S} {F : W.J × Space → ℂ}

/-- A function which is smooth by local extension is the restriction of a function on `ℝ × ℝ³`
that is smooth on the closed strip. -/
theorem strip_rep (hF : LocallyExtends A ∞ F) : ∃ f : ℝ × Space → ℂ,
    ContDiffOn ℝ ∞ f (Icc W.a W.b ×ˢ univ) ∧ f ∘ incl = F := by
  have key (L : ℂ →L[ℝ] ℝ) : SmoothScalar A fun q => L (F q) := by
    refine smoothScalar_iff.mpr fun p a hp => ?_
    obtain ⟨g,O,hO,hm,hg,he⟩ := hF p a hp
    exact ⟨L ∘ g,O,hO,hm,L.contDiff.comp_contDiffOn hg,fun y hy => congrArg L (he hy)⟩
  let f : ℝ × Space → ℂ := fun z => F (projIcc W.a W.b W.lt.le z.1,z.2)
  have hf : f ∘ incl = F := by
    funext q
    exact congrArg F (Prod.ext (projIcc_val W.lt.le q.1) rfl)
  refine ⟨f,?_,hf⟩
  have h₁ := strip_smooth W (F := fun z => (f z).re) (key Complex.reCLM) fun q =>
    congrArg Complex.re (congrFun hf q)
  have h₂ := strip_smooth W (F := fun z => (f z).im) (key Complex.imCLM) fun q =>
    congrArg Complex.im (congrFun hf q)
  refine ((Complex.ofRealCLM.contDiff.comp_contDiffOn h₁).add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn h₂).mul
      (contDiffOn_const (c := Complex.I)))).congr fun z _ => ?_
  exact (Complex.re_add_im (f z)).symm

/-- The coordinate gradient `D_xF`. -/
def spatial (F : W.J × Space → ℂ) (q : W.J × Space) : Gradient 3 ℂ :=
  arr (fderiv ℝ (fun y => F (q.1,y)) q.2)

variable (hF : LocallyExtends A ∞ F)
include hF

theorem slice_contDiff (t : W.J) : ContDiff ℝ ∞ fun x => F (t,x) := by
  obtain ⟨f,hf,rfl⟩ := strip_rep hF
  exact Framed.strip_slice hf t

theorem extends_continuous : Continuous F := by
  obtain ⟨f,hf,rfl⟩ := strip_rep hF
  exact hf.continuousOn.comp_continuous incl_continuous incl_mem

theorem spatial_continuous : Continuous (spatial F) := by
  obtain ⟨f,hf,rfl⟩ := strip_rep hF
  have h := (Restart.Completed.spatial_continuous (f := fun t x => f (t,x)) W.lt hf).comp_continuous
    (f := (incl : W.J × Space → ℝ × Space)) incl_continuous incl_mem
  exact (Restart.Completed.arrE 3 ℂ).continuous.comp h

/-- The length `|dF|` of the frame differential on the slices. -/
theorem herm_slope (D : Framed S) (t : W.J) (x : Space) :
    herm (gradLen (D.setting W)) F (t,x) = slopeLen D W t (fun y => F (t,y)) x := by
  obtain ⟨f,hf,rfl⟩ := strip_rep hF
  rw [slopeLen_eq,D.herm_grad hf t x,D.leaf_eq W t]
  rfl

end Smooth

section Paths

variable {S : ℝ} {D : Framed S} {W : Window S} {lam K : ℝ} (hc : D.Cut W lam K)
include hc

/-- The slices of a continuous field in `L²(dV)` are a path in `L²(I;L²(dx))`. -/
theorem slice_path {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {G : W.J × Space → E} (hG : Continuous G) (h₂ : MemLp G 2 (D.vol W)) :
    ∃ P : Lp (Square E) 2 (stripTime W.a W.b), ∀ᵐ t ∂W.dt,
      (P t.val : Space → E) =ᵐ[volume] fun x => G (t,x) := by
  letI := FiniteDimensional.proper_rclike ℂ E
  let f₀ : ℝ × Space → E := Function.extend incl G 0
  have he (q : W.J × Space) : f₀ (incl q) = G q := (incl_measurable W).injective.extend_apply G 0 q
  have hm : StronglyMeasurable f₀ := (incl_measurable W).stronglyMeasurable_extend
    hG.stronglyMeasurable stronglyMeasurable_zero
  have hf₀ : MemLp f₀ 2 ((stripTime W.a W.b).prod volume) := by
    rw [← (incl_preserving W).map_eq]
    refine (incl_measurable W).memLp_map_measure_iff.mpr ?_
    rw [show f₀ ∘ incl = G from funext he]
    exact hc.memLp_vol.mp h₂
  obtain ⟨Φ,hΦ⟩ := Restart.Completed.Background.interval_slices ℂ E (Icc W.a W.b) 3
  refine ⟨Φ (hf₀.toLp f₀),?_⟩
  filter_upwards [ae_window W (hΦ f₀ hf₀),
    ae_window W (Fourier.ProductL2.slice_mem hm hf₀)] with t h₁ h₃
  rw [h₁]
  exact (Fourier.ProductL2.coe_slice h₃).trans (.of_forall fun x => he (t,x))

variable {F : W.J × Space → ℂ}

/-- Item 1, the path in `L¹(I;L²(dx))`. -/
theorem sum_path (hF : Continuous F) (h₂ : MemLp F 2 (D.vol W)) :
    ∃ P : SumForcing W.a W.b, ∀ᵐ t ∂W.dt, (P t.val : Space → ℂ) =ᵐ[volume] fun x => F (t,x) := by
  obtain ⟨P,hP⟩ := slice_path hc hF h₂
  refine ⟨lower (stripTime W.a W.b) one_le_two P,?_⟩
  filter_upwards [hP,ae_window W (lower_ae one_le_two P)] with t h₁ h₃
  rw [h₃]
  exact h₁

/-- Item 1, the bound on a closed subinterval `J = [α,β]` with `|J| = β - α ≥ 0`. -/
theorem time_bound (hF : Continuous F) {α β : ℝ} (h : α ≤ β) (hs : Icc α β ⊆ Icc W.a W.b) :
    ∫⁻ t in {t : W.J | t.val ∈ Icc α β}, eLpNorm (fun x => F (t,x)) 2 (D.μ (D.time W t)) ∂W.dt ≤
      ENNReal.ofReal √(2 * (β - α)) *
        eLpNorm F 2 ((D.vol W).restrict {q | q.1.val ∈ Icc α β}) := by
  set J : Set W.J := {t | t.val ∈ Icc α β}
  set R : Set (W.J × Space) := {q | q.1.val ∈ Icc α β}
  have hJ : MeasurableSet J := measurable_subtype_coe measurableSet_Icc
  have hR : MeasurableSet R := measurable_fst hJ
  have hν : W.dt J = ENNReal.ofReal (β - α) := by
    have h := (measurePreserving_subtype_coe (μa := (volume : Measure ℝ))
      (s := Icc W.a W.b) measurableSet_Icc).measure_preimage
        (s := Icc α β) measurableSet_Icc.nullMeasurableSet
    rw [Measure.restrict_apply measurableSet_Icc,inter_eq_left.mpr hs,Real.volume_Icc] at h
    exact h
  have hm : Measurable fun q => ‖R.indicator F q‖ₑ := (hF.measurable.indicator hR).enorm
  have hn : Measurable (D.norm W 2 F) :=
    D.norm_measurable W hF.measurable.enorm ENNReal.ofNat_ne_top
  have h₁ : ∫⁻ t in J, D.norm W 2 F t ∂W.dt ≤
      eLpNorm (D.norm W 2 F) 2 (W.dt.restrict J) * W.dt J ^ (1/2:ℝ) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2)
      (hn.aestronglyMeasurable (μ := W.dt.restrict J))
    rw [eLpNorm_one_eq_lintegral_enorm,Measure.restrict_apply_univ] at h
    refine h.trans_eq ?_
    norm_num
  have h₂ : eLpNorm (D.norm W 2 F) 2 (W.dt.restrict J) = D.mixed W 2 2 (R.indicator F) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hJ]
    refine congrArg (fun u => eLpNorm u 2 W.dt) (funext fun t => ?_)
    by_cases ht : t ∈ J
    · rw [indicator_of_mem ht]
      exact congrArg (fun u => eLpNorm u 2 (D.μ (D.time W t)))
        (funext fun x => (indicator_of_mem (s := R) (a := (t,x)) ht F).symm)
    · rw [indicator_of_notMem ht]
      refine (eLpNorm_zero (ε := ℂ) (p := 2) (μ := D.μ (D.time W t))).symm.trans ?_
      exact congrArg (fun u => eLpNorm u 2 (D.μ (D.time W t)))
        (funext fun x => (indicator_of_notMem (s := R) (a := (t,x)) ht F).symm)
  have h₃ := (D.measure_bounds W hm hc.lapse).2.1
  have h₄ : D.total W 2 (R.indicator F) = eLpNorm F 2 ((D.vol W).restrict R) :=
    eLpNorm_indicator_eq_eLpNorm_restrict hR
  rw [h₂,hν] at h₁
  rw [h₄] at h₃
  refine h₁.trans ((mul_le_mul_left h₃ _).trans_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr h) (by norm_num),← Real.sqrt_eq_rpow,
    mul_right_comm,← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← Real.sqrt_mul zero_le_two]

variable (hF : LocallyExtends A ∞ F)
include hF

/-- The gradient in the joint measure `dt dx`. -/
theorem spatial_two : D.total W 2 (spatial F) ≤
      ENNReal.ofReal √lam * D.total W 2 (herm (gradLen (D.setting W)) F) ∧
    eLpNorm (spatial F) 2 (W.dt.prod volume) ≤
      ENNReal.ofReal (√2 * lam ^ (5/4:ℝ)) * D.total W 2 (herm (gradLen (D.setting W)) F) := by
  have hl : 0 < lam := zero_lt_one.trans_le hc.one_le_lam
  have h₁ : D.total W 2 (spatial F) ≤
      ENNReal.ofReal √lam * D.total W 2 (herm (gradLen (D.setting W)) F) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun q => ?_) 2
    refine (gradient_le hc q.1 (fun y => F (q.1,y)) q.2).trans ?_
    rw [← herm_slope hF D q.1 q.2]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _)
  refine ⟨h₁,((hc.total_bounds (spatial F)).2.trans (mul_le_mul_right h₁ _)).trans_eq ?_⟩
  rw [← mul_assoc,← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg hl.le _)),mul_assoc,Real.sqrt_eq_rpow lam,← Real.rpow_add hl]
  norm_num

/-- Item 2, the bound `∫_I ‖D_xF(t)‖² dt ≤ 2Λ^{5/2}‖dF‖²`. -/
theorem gradient_integral :
    ∫⁻ t, eLpNorm (fun x => arr (fderiv ℝ (fun y => F (t,y)) x)) 2 volume ^ 2 ∂W.dt ≤
      ENNReal.ofReal (2 * lam ^ (5/2:ℝ)) *
        D.total W 2 (herm (gradLen (D.setting W)) F) ^ 2 := by
  have hl : 0 < lam := zero_lt_one.trans_le hc.one_le_lam
  have he : ∫⁻ t, eLpNorm (fun x => arr (fderiv ℝ (fun y => F (t,y)) x)) 2 volume ^ 2 ∂W.dt =
      eLpNorm (spatial F) 2 (W.dt.prod volume) ^ 2 := by
    rw [enorm_square,lintegral_prod _
      ((spatial_continuous hF).measurable.enorm.pow_const 2).aemeasurable]
    exact lintegral_congr fun t => enorm_square _
  rw [he]
  refine (pow_le_pow_left' (spatial_two hc hF).2 2).trans_eq ?_
  rw [mul_pow,← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hl.le _)),
    mul_pow,Real.sq_sqrt zero_le_two,← Real.rpow_natCast (lam ^ (5/4:ℝ)),← Real.rpow_mul hl.le]
  norm_num

/-- Item 2, the path in `L²(I;Ḣ¹(dx))`. -/
theorem hom_path (hd : D.total W 2 (herm (gradLen (D.setting W)) F) < ⊤)
    (h : MemLp F 2 (D.vol W) ∨ ∀ᵐ t ∂W.dt, MemLp (fun x => F (t,x)) 6 volume) :
    ∃ P : HomForcing W.a W.b, ∀ᵐ t ∂W.dt,
      ((P t.val).value : Space → ℂ) =ᵐ[volume] (fun x => F (t,x)) ∧
      ((P t.val).gradient : Space → Gradient 3 ℂ) =ᵐ[volume]
        fun x => arr (fderiv ℝ (fun y => F (t,y)) x) := by
  have hG : MemLp (spatial F) 2 (D.vol W) :=
    ⟨(spatial_continuous hF).aestronglyMeasurable,(spatial_two hc hF).1.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hd)⟩
  obtain ⟨Q,hQ⟩ := slice_path hc (spatial_continuous hF) hG
  -- the weak gradient of almost every slice
  have hw (t : W.J) (j : Fin 3) : HasWeakDeriv volume (⊤ : Opens Space) [axis j]
      (fun x => F (t,x)) fun x => arr (fderiv ℝ (fun y => F (t,y)) x) j :=
    hasWeakDeriv_of_contDiffOn ((slice_contDiff hF t).of_le (by simp)).contDiffOn (axis j)
  have h₂ : ∀ᵐ t ∂W.dt, MemLp (fun x => arr (fderiv ℝ (fun y => F (t,y)) x)) 2 volume := by
    filter_upwards [hQ] with t ht using (Lp.memLp (Q t.val)).ae_eq ht
  have h₆ : ∀ᵐ t ∂W.dt, MemLp (fun x => F (t,x)) 6 volume := by
    rcases h with h | h
    · obtain ⟨P,hP⟩ := slice_path hc (extends_continuous hF) h
      filter_upwards [hP,h₂] with t h₁ h₃
      exact (h1_l6 ℂ ((Lp.memLp (P t.val)).ae_eq h₁) (hw t) (memLp_piLp_iff.mp h₃)).1
    · exact h
  let T := ContinuousLinearMap.adjoint gradientL.toContinuousLinearMap
  have hT (u : HomOne) : T (gradientL u) = u := by
    have h := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self
      gradientL.toContinuousLinearMap).mp gradientL.norm_map
    exact congrArg (fun L : HomOne →L[ℂ] HomOne => L u) h
  refine ⟨T.compLp Q,?_⟩
  filter_upwards [hQ,h₂,h₆,ae_window W (T.coeFn_compLp Q)] with t e₁ e₂ e₃ e₄
  obtain ⟨u,hu,hu'⟩ := exists_representative ℂ
    (⟨(slice_contDiff hF t).continuous.locallyIntegrable.locallyIntegrableOn _,hw t⟩ :
      HasWeakGradient ⊤ (fun x => F (t,x)) fun x => arr (fderiv ℝ (fun y => F (t,y)) x)) e₃ e₂
  have hq : Q t.val = gradientL u := by
    refine Lp.ext (e₁.trans ?_)
    rw [gradientL_apply]
    exact hu'.symm
  rw [e₄,hq,hT u]
  exact ⟨hu,hu'⟩

end Paths

/-- Lemma `st:fd149-1:sources`. The paths agree with the slices of F for almost every time. -/
theorem WaveData.sources {S : ℝ} {D : Data S} {Λ K ε M η : ℝ} (h : WaveData D Λ K ε M η)
    {F : D.full.J × Space → ℂ} (hF : LocallyExtends A ∞ F) :
    (MemLp F 2 (D.vol D.full) →
      (∃ P : SumForcing 0 S, ∀ᵐ t ∂D.full.dt,
        (P t.val : Space → ℂ) =ᵐ[volume] fun x => F (t,x)) ∧
      ∀ α β : ℝ, α ≤ β → Icc α β ⊆ Icc 0 S →
        ∫⁻ t in {t : D.full.J | t.val ∈ Icc α β},
            eLpNorm (fun x => F (t,x)) 2 (D.μ (D.time D.full t)) ∂D.full.dt ≤
          ENNReal.ofReal √(2 * (β - α)) *
            eLpNorm F 2 ((D.vol D.full).restrict {q | q.1.val ∈ Icc α β})) ∧
    (D.total D.full 2 (herm (gradLen (D.setting D.full)) F) < ⊤ →
      (MemLp F 2 (D.vol D.full) ∨ ∀ᵐ t ∂D.full.dt, MemLp (fun x => F (t,x)) 6 volume) →
      (∃ P : HomForcing 0 S, ∀ᵐ t ∂D.full.dt,
        ((P t.val).value : Space → ℂ) =ᵐ[volume] (fun x => F (t,x)) ∧
        ((P t.val).gradient : Space → Gradient 3 ℂ) =ᵐ[volume]
          fun x => arr (fderiv ℝ (fun y => F (t,y)) x)) ∧
      ∫⁻ t, eLpNorm (fun x => arr (fderiv ℝ (fun y => F (t,y)) x)) 2 volume ^ 2 ∂D.full.dt ≤
        ENNReal.ofReal (2 * Λ ^ (5/2:ℝ)) *
          D.total D.full 2 (herm (gradLen (D.setting D.full)) F) ^ 2) :=
  ⟨fun h₂ => ⟨sum_path h.cut (extends_continuous hF) h₂,fun _ _ hs hs' =>
      time_bound h.cut (extends_continuous hF) hs hs'⟩,
    fun hd h' => ⟨hom_path h.cut hF hd h',gradient_integral h.cut hF⟩⟩

end Curvature.Strichartz.FixedFace
