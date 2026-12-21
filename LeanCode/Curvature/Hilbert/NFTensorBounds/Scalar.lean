import Curvature.Hilbert.EndCutoffs
import Curvature.Calculus.LapseEnergy.Tests

/-!
# Removing the compact support condition

The scalar estimate in Lemma 6.25 is used with a majorant for the
differential. Work on the whole manifold and let the compact
exhaustion radius tend to infinity. The extra term is the original
L² norm times a quantity tending to zero.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Bundle
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Hilbert
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

namespace NFTensorBounds
open ManifoldEnergy (SobolevBound tests d frame smooth chain_tests)
open Green.LapseEnergy (norm_d test_mem)
open Green.Acceleration (length_eq)
open EndProfile (speed standard standard_profile)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {n : ℕ} {R₀ Λ S : ℝ} (A : ControlledEnds hg n R₀ Λ)
    (hS : SobolevBound hg S)
    {f G : M → ℝ} {β : ℝ}

include hS in
theorem test_six (t : tests M) :
    eLpNorm t.val 6 (volumeMeasure hg) ≤
      ENNReal.ofReal S * eLpNorm (hg.differentialNorm t.val) 2 (volumeMeasure hg) := by
  have he := hS.2 t
  simp only [length_eq hg] at he
  have hb := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_toReal ((chain_tests hg (frame hg)).value t).2.ne,
    ENNReal.ofReal_mul hS.1,ENNReal.ofReal_toReal (test_mem hg t).2.ne] at hb
  exact hb

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
private theorem product (hg : IsRiemannian I g) {c : M → ℝ}
    (hc : ContMDiff I ℝ₀ ∞ c) (hf : ContMDiff I ℝ₀ ∞ f)
    (x : M) (hc₀ : c x ∈ Icc 0 1) (hf₀ : 0 ≤ f x)
    (hβ : hg.differentialNorm c x ≤ β) (hd : hg.differentialNorm f x ≤ G x) :
    hg.differentialNorm (c*f) x ≤ (G + β • f) x := by
  letI : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := hg.tangentMetric
  have hn := (hg.differentialNorm_nonneg _ _).trans hd
  have hb := (hg.differentialNorm_nonneg _ _).trans hβ
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h (r : M → ℝ) : ‖mvfderiv I r x v‖ ≤ hg.differentialNorm r x * ‖v‖ := by
    have hh := (mfderiv I ℝ₀ r x).le_opNorm v
    rw [norm_tangentSpace_vectorSpace] at hh
    exact hh
  rw [norm_tangentSpace_vectorSpace]
  change ‖mvfderiv I (c*f) x v‖ ≤ _
  rw [mvfderiv_mul (hc.mdifferentiable (by simp) x) (hf.mdifferentiable (by simp) x),
    add_apply,smul_apply,smul_apply,add_mul,mul_comm β,mul_assoc]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hc₀.1,Real.norm_of_nonneg hf₀]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hc₀.2).trans
    ((h f).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))))
    (mul_le_mul_of_nonneg_left ((h c).trans (mul_le_mul_of_nonneg_right hβ (norm_nonneg _))) hf₀)

include hS in
theorem localized {c : M → ℝ} (hc : ContMDiff I ℝ₀ ∞ c) (hk : HasCompactSupport c)
    (hc₀ : ∀ x, c x ∈ Icc 0 1) (hβ : ∀ x, hg.differentialNorm c x ≤ β)
    (hf : ContMDiff I ℝ₀ ∞ f) (hn : ∀ x, 0 ≤ f x)
    (hm : MemLp f 2 (volumeMeasure hg)) (hG : MemLp G 2 (volumeMeasure hg))
    (hd : ∀ x, hg.differentialNorm f x ≤ G x) :
    eLpNorm (c*f) 6 (volumeMeasure hg) ≤ ENNReal.ofReal S *
      (eLpNorm G 2 (volumeMeasure hg) + ENNReal.ofReal β * eLpNorm f 2 (volumeMeasure hg)) := by
  let t : tests M := ⟨_,hc.mul hf,hk.mul_right (f' := f)⟩
  have h₁ : eLpNorm (hg.differentialNorm (c*f)) 2 (volumeMeasure hg) ≤
      eLpNorm (G + β • f) 2 (volumeMeasure hg) := by
    refine eLpNorm_mono fun x => ?_
    rw [Real.norm_of_nonneg (hg.differentialNorm_nonneg _ _)]
    exact (product hg hc hf x (hc₀ x) (hn x) (hβ x) (hd x)).trans (le_abs_self _)
  have h₂ : eLpNorm (β • f) 2 (volumeMeasure hg) ≤
      ENNReal.ofReal β * eLpNorm f 2 (volumeMeasure hg) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) _
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg ((hg.differentialNorm_nonneg _ _).trans (hβ x))]
  exact (test_six hS t).trans (mul_le_mul_right (h₁.trans
    ((eLpNorm_add_le hG.1 (hm.1.const_smul β) (by norm_num)).trans
      (add_le_add le_rfl h₂))) _)

include A hS in
theorem scalar_cutoff {χ : ℝ → ℝ} (hχ : EndProfile χ)
    (hf : ContMDiff I ℝ₀ ∞ f) (hn : ∀ x, 0 ≤ f x)
    (hm : MemLp f 2 (volumeMeasure hg)) (hG : MemLp G 2 (volumeMeasure hg))
    (hd : ∀ x, hg.differentialNorm f x ≤ G x) :
    eLpNorm f 6 (volumeMeasure hg) ≤ ENNReal.ofReal S * eLpNorm G 2 (volumeMeasure hg) := by
  let R (j : ℕ) := 2*R₀ + j
  let c (j : ℕ) := A.cutoff χ (R j)
  let β (j : ℕ) := √Λ * speed χ / R j
  have hr (j) : 2*R₀ ≤ R j := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hr' : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_left
      (show 0 ≤ 2*R₀ by linarith [A.radius])) tendsto_natCast_atTop_atTop
  have hc (j) := A.cutoff_smooth hχ (hr j)
  have ht (x : M) : Tendsto (fun j => (c j * f) x) atTop (𝓝 (f x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr'.eventually (A.cutoff_eventually hχ x)] with j hj
    rw [Pi.mul_apply,show c j x = 1 from hj,one_mul]
  have hb : Tendsto β atTop (𝓝 0) := tendsto_const_nhds.div_atTop hr'
  have hu := ENNReal.Tendsto.mul_const (b := eLpNorm f 2 (volumeMeasure hg))
    (ENNReal.tendsto_ofReal hb) (Or.inr hm.2.ne)
  rw [ENNReal.ofReal_zero,zero_mul] at hu
  have hv := (tendsto_const_nhds (x := eLpNorm G 2 (volumeMeasure hg))).add hu
  rw [add_zero] at hv
  have hw := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal S) hv
    (Or.inr ENNReal.ofReal_ne_top)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun j => c j * f)
    (fun j => ((hc j).continuous.mul hf.continuous).aestronglyMeasurable)
    f (.of_forall ht)).trans ((liminf_le_liminf ?_).trans_eq hw.liminf_eq)
  exact .of_forall fun j => localized hS (hc j) (A.cutoff_compact hχ (hr j))
    (A.cutoff_range hχ (R j)) (fun x => (length_eq hg _ x).symm.trans_le
      (A.cutoff_gradient hχ (hr j) x)) hf hn hm hG hd

end NFTensorBounds
end Curvature.Hilbert
