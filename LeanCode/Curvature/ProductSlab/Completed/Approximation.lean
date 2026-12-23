import Curvature.ProductSlab.Completed.Local
import Curvature.Restart.Completed.Spaces.Density
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Compact approximation of data and forcing terms

Lemma `st:fd160-1:approximation`. The data are approximated in the coordinate spaces. For the
sources let `X = L²(dx)`, `p = 1` or `X = Ḣ¹`, `p = 2`. An indicator with value `w ∈ X` is the
limit of products `θ(t)φ(x)` of compact smooth functions, since the product is continuous on
`X × L^p(I)`. Finite sums of such products are dense because simple functions are.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Curvature.Sobolev.Homogeneous
noncomputable section

namespace Curvature.ProductSlab

open Angular (Space)
open Restart.Completed (HomOne Square Energy Graph testClass testClass_value testSquare test_square
  energyTest graphTest energy_dense graph_dense velocity_homogeneous velocity_square)
open _root_.Curvature.Sobolev.Homogeneous (Test DotH1)

section Tensor

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a b : ℝ} {V : X → Space → ℂ} {T : Test ℂ → X}

variable (p a b V) in
/-- The curves with a compact smooth joint representative. -/
def smoothCurves : Set (Lp X p (stripTime a b)) :=
  {G | ∃ f : ℝ × Space → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ Joint a b (fun t => V (G t)) f}

variable (hV : ∀ φ : Test ℂ, V (T φ) =ᵐ[volume] φ)
    (hadd : ∀ u v, V (u + v) =ᵐ[volume] V u + V v)
    (hsmul : ∀ (c : ℂ) u, V (c • u) =ᵐ[volume] c • V u)

include hadd in
omit [NormedSpace ℂ X] in
theorem smoothCurves_closure {F G : Lp X p (stripTime a b)}
    (hF : F ∈ closure (smoothCurves p a b V)) (hG : G ∈ closure (smoothCurves p a b V)) :
    F + G ∈ closure (smoothCurves p a b V) := by
  refine map_mem_closure₂ continuous_add hF hG fun F ⟨f,h₁,h₂,h₃⟩ G ⟨g,k₁,k₂,k₃⟩ => ?_
  refine ⟨f + g,h₁.add k₁,h₂.add k₂,(h₃.add k₃).congr ?_⟩
  filter_upwards [Lp.coeFn_add F G] with t ht
  rw [ht]
  exact (hadd _ _).symm

include hV hsmul in
/-- A product of compact smooth functions of time and space. -/
theorem product_mem (φ : Test ℂ) {θ : Lp ℝ p (stripTime a b)} {g : ℝ → ℝ}
    (hg : θ =ᵐ[stripTime a b] g) (hk : HasCompactSupport g) (hs : ContDiff ℝ ∞ g) :
    (ContinuousLinearMap.lsmul ℝ ℝ (E := X)).flip.compLpL₂ p (stripTime a b) (T φ) θ ∈
      smoothCurves p a b V := by
  have hc : ContDiff ℝ ∞ fun z : ℝ × Space => (g z.1 : ℂ) * φ z.2 :=
    (Complex.ofRealCLM.contDiff.comp (hs.comp contDiff_fst)).mul (φ.contDiff.comp contDiff_snd)
  refine ⟨fun z => (g z.1 : ℂ) * φ z.2,hc,?_,hc.continuous.measurable,?_⟩
  · refine HasCompactSupport.intro (hk.isCompact.prod φ.hasCompactSupport.isCompact) fun z hz => ?_
    rcases not_and_or.mp hz with h | h
    · rw [image_eq_zero_of_notMem_tsupport h,Complex.ofReal_zero,zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport h,mul_zero]
  · filter_upwards [hg,((ContinuousLinearMap.lsmul ℝ ℝ (E := X)).flip (T φ)).coeFn_compLp θ]
      with t h₁ h₂
    have he : ((ContinuousLinearMap.lsmul ℝ ℝ (E := X)).flip.compLpL₂ p (stripTime a b) (T φ) θ) t =
        (g t : ℂ) • T φ := h₂.trans (by rw [h₁]; exact (Complex.coe_smul _ _).symm)
    rw [he]
    refine EventuallyEq.symm ((hsmul _ _).trans ?_)
    filter_upwards [hV φ] with x hx
    rw [Pi.smul_apply,hx]
    rfl

include hV hadd hsmul in
/-- Curves with compact smooth representatives are dense. -/
theorem smooth_dense (hp : p ≠ ⊤) (hT : DenseRange T) (F : Lp X p (stripTime a b)) :
    F ∈ closure (smoothCurves p a b V) := by
  refine Lp.induction hp (motive := fun F => F ∈ closure (smoothCurves p a b V)) ?_ ?_
    isClosed_closure F
  · intro c s hs hμ
    let Φ := (ContinuousLinearMap.lsmul ℝ ℝ (E := X)).flip.compLpL₂ p (stripTime a b)
    have h₁ : c ∈ closure (range T) := hT c
    have h₂ : indicatorConstLp p hs hμ.ne (1:ℝ) ∈ closure {θ : Lp ℝ p (stripTime a b) |
        ∃ g : ℝ → ℝ, θ =ᵐ[stripTime a b] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g} :=
      Lp.dense_hasCompactSupport_contDiff hp _
    have h := map_mem_closure₂ (f := fun u θ => Φ u θ)
      (Φ.continuous.comp continuous_fst |>.clm_apply continuous_snd) h₁ h₂
      (u := smoothCurves p a b V) (by
        rintro - ⟨φ,rfl⟩ θ ⟨g,h₁,h₂,h₃⟩
        exact product_mem hV hsmul φ h₁ h₂ h₃)
    refine Eq.mpr (congrArg (· ∈ closure (smoothCurves p a b V)) (Lp.ext ?_)) h
    have h₃ := ((ContinuousLinearMap.lsmul ℝ ℝ (E := X)).flip c).coeFn_compLp
      (indicatorConstLp p hs hμ.ne (1:ℝ))
    filter_upwards [h₃,indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμ.ne) (c := (1:ℝ)),
      indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμ.ne) (c := c)] with t e₁ e₂ e₃
    refine e₃.trans (Eq.symm (e₁.trans ?_))
    rw [e₂]
    by_cases ht : t ∈ s
    · rw [indicator_of_mem ht,indicator_of_mem ht]
      exact one_smul ℝ c
    · rw [indicator_of_notMem ht,indicator_of_notMem ht]
      exact zero_smul ℝ c
  · exact fun f g hf hg _ => smoothCurves_closure hadd

end Tensor

variable {a b : ℝ}

theorem square_dense : DenseRange testSquare := by
  refine Metric.denseRange_iff.mpr fun w ε hε => ?_
  obtain ⟨ψ,hψ⟩ := velocity_square w hε
  exact ⟨ψ,by rwa [dist_comm,dist_eq_norm]⟩

theorem class_dense : DenseRange testClass := by
  refine Metric.denseRange_iff.mpr fun w ε hε => ?_
  obtain ⟨ψ,hψ⟩ := velocity_homogeneous w hε
  exact ⟨ψ,by rwa [dist_comm,dist_eq_norm]⟩

/-- Lemma `st:fd160-1:approximation` for `E₀` and `𝓕₀`. -/
theorem sum_approximation (z : Energy) (F : SumForcing a b) :
    ∃ (ζ : ℕ → Test ℂ × Test ℂ) (G : ℕ → SumForcing a b) (f : ℕ → ℝ × Space → ℂ),
      Tendsto (fun j => energyTest (ζ j)) atTop (𝓝 z) ∧ Tendsto G atTop (𝓝 F) ∧
        ∀ j, ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧ Joint a b (fun t => G j t) (f j) := by
  obtain ⟨u,hu,hz⟩ := mem_closure_iff_seq_limit.mp (energy_dense z)
  choose ζ hζ using hu
  have h := smooth_dense (p := 1) (a := a) (b := b) (V := fun u : Square ℂ => (u : Space → ℂ))
    (T := testSquare) (fun φ => (test_square φ).coeFn_toLp) (fun u v => Lp.coeFn_add u v)
    (fun c u => Lp.coeFn_smul c u) ENNReal.one_ne_top square_dense F
  obtain ⟨G,hG,hF⟩ := mem_closure_iff_seq_limit.mp h
  choose f hf using hG
  exact ⟨ζ,G,f,hz.congr fun j => (hζ j).symm,hF,hf⟩

/-- Lemma `st:fd160-1:approximation` for `E_*` and `𝓕_*`. -/
theorem hom_approximation {η : Ioc (0:ℝ) 1} (z : Graph η) (F : HomForcing a b) :
    ∃ (ζ : ℕ → Test ℂ × Test ℂ) (G : ℕ → HomForcing a b) (f : ℕ → ℝ × Space → ℂ),
      Tendsto (fun j => graphTest η (ζ j)) atTop (𝓝 z) ∧ Tendsto G atTop (𝓝 F) ∧
        ∀ j, ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
          Joint a b (fun t => (G j t).value) (f j) := by
  obtain ⟨u,hu,hz⟩ := mem_closure_iff_seq_limit.mp (graph_dense η z)
  choose ζ hζ using hu
  have h := smooth_dense (p := 2) (a := a) (b := b)
    (V := fun u : HomOne => (u.value : Space → ℂ)) (T := testClass) testClass_value
    (fun u v => Lp.coeFn_add u.value v.value) (fun c u => Lp.coeFn_smul c u.value)
    ENNReal.ofNat_ne_top class_dense F
  obtain ⟨G,hG,hF⟩ := mem_closure_iff_seq_limit.mp h
  choose f hf using hG
  exact ⟨ζ,G,f,hz.congr fun j => (hζ j).symm,hF,hf⟩

end Curvature.ProductSlab
