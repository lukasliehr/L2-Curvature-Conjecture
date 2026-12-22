import Curvature.Measure.Coarea.Parts.Test
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Weighted complex integration by parts on a Riemannian manifold

Lemma `st:coarea:ibp`. The two complex functions may have noncompact
support individually. Every summand is integrable for both measures.
The product is bilinear, with no conjugation on the second factor.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Coarea.Parts

section Measures

variable {Q : Type*} [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q] [T2Space Q]
    {μ : Measure Q} {w : Q → ℝ} {F : Q → ℂ}

structure Both (μ : Measure Q) (w : Q → ℝ) (F : Q → ℂ) : Prop where
  base : Integrable F μ
  weighted : Integrable F (μ.withDensity fun p => ENNReal.ofReal (w p))
  product : Integrable (fun p => w p • F p) μ

theorem both [IsLocallyFiniteMeasure μ] (hw : Continuous w) (hp : ∀ p, 0 < w p)
    {K : Set Q} (hk : IsCompact K) (hc : Continuous F) (hz : ∀ p ∉ K, F p = 0) :
    Both μ w F := by
  have hi : Integrable (fun p => w p • F p) μ :=
    (hw.smul hc).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hk fun p h => by rw [Pi.smul_apply',hz p h,smul_zero])
  refine ⟨hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hk hz),?_,hi⟩
  rw [integrable_withDensity_iff_integrable_smul' hw.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (hp _).le] using hi

omit [T2Space Q] in
theorem weighted_integral (μ : Measure Q) (hw : Continuous w) (hp : ∀ p, 0 < w p)
    (F : Q → ℂ) :
    (∫ p, F p ∂μ.withDensity fun x => ENNReal.ofReal (w x)) = ∫ p, w p • F p ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _).le]

end Measures

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [MeasurableSpace M] [BorelSpace M]
    {f h : M → ℂ} {w : M → ℝ}
    {X : ∀ p : M, TangentSpace 𝓘(ℝ,E) p}

local notation "I" => 𝓘(ℝ,E)

set_option backward.isDefEq.respectTransparency false

structure Terms (μ : Measure M) (X : ∀ p : M, TangentSpace I p) (d w : M → ℝ) (f h : M → ℂ) :
    Prop where
  left : Both μ w (fun p => f p * mvfderiv I h p (X p))
  derivative : Both μ w (fun p => h p * mvfderiv I f p (X p))
  divergence : Both μ w (fun p => h p * (d p • f p))
  log : Both μ w (fun p => h p * (mvfderiv I (Real.log ∘ w) p (X p) • f p))
  right : Both μ w (fun p => h p *
    (mvfderiv I f p (X p) + (d p + mvfderiv I (Real.log ∘ w) p (X p)) • f p))

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology M] [T2Space M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)
    {g : BilinearField 𝓘(ℝ,E) M} (hg : SmoothMetric 𝓘(ℝ,E) g)

local notation "μ" => hg.volumeMeasure b
local notation "δ" => hg.divergence X

variable (hX : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent 1 (T% X)) (hw : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 1 w)
    (hp : ∀ p, 0 < w p) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) 1 f) (hh : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) 1 h)
    (hk : IsCompact (tsupport f ∩ tsupport h))

include hX hw hp hf hh hk

theorem integrable : Terms μ X δ w f h := by
  letI : IsLocallyFiniteMeasure μ := (hg.volumeMeasure_properties b).1
  have hd := hg.divergence_continuous hX
  have hl := continuous_log hX hw hp
  have hc := continuous_action hX hf
  have ha := continuous_action hX hh
  refine ⟨both hw.continuous hp hk (hf.continuous.mul ha) ?_,
    both hw.continuous hp hk (hh.continuous.mul hc) ?_,
    both hw.continuous hp hk (hh.continuous.mul (hd.smul hf.continuous)) ?_,
    both hw.continuous hp hk (hh.continuous.mul (hl.smul hf.continuous)) ?_,
    both hw.continuous hp hk (hh.continuous.mul (hc.add ((hd.add hl).smul hf.continuous))) ?_⟩
  all_goals
    intro p hz
    by_cases hpf : p ∈ tsupport f
    · have hph : p ∉ tsupport h := fun hph => hz ⟨hpf,hph⟩
      simp [image_eq_zero_of_notMem_tsupport hph,off_support hph]
    · simp [image_eq_zero_of_notMem_tsupport hpf,off_support hpf]

theorem identity :
    (∫ p, w p • (f p * mvfderiv I h p (X p)) ∂μ) =
      -(∫ p, w p • (h p * (mvfderiv I f p (X p) +
        (δ p + mvfderiv I (Real.log ∘ w) p (X p)) • f p)) ∂μ) := by
  have hi := integrable b hg hX hw hp hf hh hk
  apply eq_neg_of_add_eq_zero_left
  rw [← integral_add hi.left.product hi.right.product]
  exact integral_zero b hg hX (hw.smul (product_C1 hf hh)) (test_compact hk w)
    (hi.left.product.add hi.right.product)
    (fun p => (test_action hw hp hf hh p (X p) (δ p)).symm)

theorem weighted :
    let ν := (μ).withDensity fun p => ENNReal.ofReal (w p)
    (∫ p, f p * mvfderiv I h p (X p) ∂ν) =
      -(∫ p, h p * (mvfderiv I f p (X p) +
        (δ p + mvfderiv I (Real.log ∘ w) p (X p)) • f p) ∂ν) := by
  dsimp only
  rw [weighted_integral μ hw.continuous hp,weighted_integral μ hw.continuous hp]
  exact identity b hg hX hw hp hf hh hk

end Curvature.Coarea.Parts
