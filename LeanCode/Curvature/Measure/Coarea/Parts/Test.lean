import Curvature.Measure.Coarea.Parts.Action

/-!
# Compact testing of the complex divergence equation

For `st:coarea:ibp` apply the real divergence theorem after any
real-linear projection. The product test uses compactness only
where both factors are supported.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Coarea.Parts

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {f h : M → ℂ} {w : M → ℝ} {p : M}

local notation "I" => 𝓘(ℝ,E)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "R" => 𝓘(ℝ,ℝ)

set_option backward.isDefEq.respectTransparency false

omit [ChartedSpace E M] in
theorem test_compact [T2Space M] (hk : IsCompact (tsupport f ∩ tsupport h)) (w : M → ℝ) :
    HasCompactSupport (w • (f*h)) := by
  refine HasCompactSupport.intro hk fun x hx => ?_
  change w x • (f x * h x) = 0
  by_cases ha : x ∈ tsupport f
  · rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport h from fun hb => hx ⟨ha,hb⟩),
      mul_zero,smul_zero]
  · rw [image_eq_zero_of_notMem_tsupport ha,zero_mul,smul_zero]

theorem test_action (hw : ContMDiff I R 1 w) (hp : ∀ p, 0 < w p)
    (hf : ContMDiff I C 1 f) (hh : ContMDiff I C 1 h)
    (p : M) (v : TangentSpace I p) (d : ℝ) :
    mvfderiv I (w • (f*h)) p v + d • (w • (f*h)) p =
      w p • (f p * mvfderiv I h p v) +
      w p • (h p * (mvfderiv I f p v + (d + mvfderiv I (Real.log ∘ w) p v) • f p)) := by
  have hw' := hw.mdifferentiable one_ne_zero p
  have hlog : mvfderiv I w p v = w p * mvfderiv I (Real.log ∘ w) p v := by
    rw [log_action hw' (hp p),mul_inv_cancel_left₀ (hp p).ne']
  rw [mvfderiv_smul hw' ((product_C1 hf hh).mdifferentiable one_ne_zero p),
    add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,product (hf.mdifferentiable one_ne_zero p)
      (hh.mdifferentiable one_ne_zero p),hlog]
  simp only [Pi.mul_apply,Pi.smul_apply',Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_add]
  ring

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [T2Space M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)
    {g : BilinearField 𝓘(ℝ,E) M} (hg : SmoothMetric 𝓘(ℝ,E) g)
    {X : ∀ p : M, TangentSpace 𝓘(ℝ,E) p}

theorem projected_zero (hX : ContMDiff I (I).tangent 1 (T% X)) (hf : ContMDiff I C 1 f)
    (hk : HasCompactSupport f) {u : M → ℂ} (hu : Integrable u (hg.volumeMeasure b))
    (he : ∀ p, u p = mvfderiv I f p (X p) + hg.divergence X p • f p)
    (L : ℂ →L[ℝ] ℝ) : L (∫ p, u p ∂hg.volumeMeasure b) = 0 := by
  have hK : IsCompact (tsupport (L ∘ f) ∩ vectorSupport X) :=
    (hk.comp_left (map_zero L)).inter_right isClosed_closure
  obtain ⟨hl,hr,hi⟩ := hg.global_parts b hX (L.contDiff.contMDiff.comp hf) hK
  rw [← L.integral_comp_comm hu]
  have hu' (p : M) : L (u p) =
      mvfderiv I (L ∘ f) p (X p) + (L ∘ f) p * hg.divergence X p := by
    rw [he,map_add,map_smul,projection _ (hf.mdifferentiable one_ne_zero p),
      smul_eq_mul,mul_comm]
    rfl
  simp_rw [hu']
  rw [integral_add hr hl,hi,add_neg_cancel]

theorem integral_zero (hX : ContMDiff I (I).tangent 1 (T% X)) (hf : ContMDiff I C 1 f)
    (hk : HasCompactSupport f) {u : M → ℂ} (hu : Integrable u (hg.volumeMeasure b))
    (he : ∀ p, u p = mvfderiv I f p (X p) + hg.divergence X p • f p) :
    (∫ p, u p ∂hg.volumeMeasure b) = 0 :=
  Complex.ext (projected_zero b hg hX hf hk hu he Complex.reCLM)
    (projected_zero b hg hX hf hk hu he Complex.imCLM)

end Curvature.Coarea.Parts
