import Curvature.Weighted.Products.Basic
import Curvature.Measure.BallsDensity

/-!
# The scalar weak product rule for two local H¹ fields

For `sc:weighted:products` (6), approximate both scalar fields on a ball
containing the test support. Products converge in L¹ by the L² bounds.
Working over a real normed algebra treats complex and real scalars with
the same real test functions.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions

noncomputable section

namespace Curvature.Weighted
open Sobolev Mixed

variable {𝕜 : Type*} [RCLike 𝕜] {f g : X → 𝕜}

namespace ScalarProduct

/-- All representatives, including the limits, are square-integrable. -/
structure Approximates (μ : Measure X) (F : ℕ → X → 𝕜) (f : X → 𝕜) : Prop where
  mem : MemLp f 2 μ
  seq : ∀ n, MemLp (F n) 2 μ
  tends : Tendsto (fun n => eLpNorm (F n - f) 2 μ) atTop (𝓝 0)

variable {μ : Measure X} {F G : ℕ → X → 𝕜}

private theorem l2_product (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    eLpNorm (f * g) 1 μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ :=
  by
    have hh := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 2) (q := 2) (r := 1)
      hf.1 hg.1 (fun a b => a * b) 1 (.of_forall fun x => by simp [nnnorm_mul])
    simpa only [ENNReal.coe_one, one_mul] using! hh

theorem Approximates.product (hF : Approximates μ F f) (hG : Approximates μ G g) :
    Tendsto (fun n => eLpNorm (F n * G n - f * g) 1 μ) atTop (𝓝 0) := by
  have ht := hG.tends.add (tendsto_const_nhds (x := eLpNorm g 2 μ))
  rw [zero_add] at ht
  have h₁ := ENNReal.Tendsto.mul hF.tends (Or.inr hG.mem.2.ne) ht (Or.inr ENNReal.zero_ne_top)
  have h₂ := ENNReal.Tendsto.const_mul hG.tends (Or.inr hF.mem.2.ne)
  have h := h₁.add h₂
  rw [zero_mul, mul_zero, add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) ?_
  intro n
  have hdf := (hF.seq n).sub hF.mem
  have hdg := (hG.seq n).sub hG.mem
  have hg := eLpNorm_add_le hdg.1 hG.mem.1 (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [sub_add_cancel] at hg
  dsimp only
  rw [show F n * G n - f * g = (F n - f) * G n + f * (G n - g) by ring]
  refine (eLpNorm_add_le (hdf.1.mul (hG.seq n).1) (hF.mem.1.mul hdg.1) le_rfl).trans
    (add_le_add ?_ ?_)
  · exact (l2_product hdf (hG.seq n)).trans (mul_le_mul_right hg _)
  · exact l2_product hF.mem hdg

theorem Approximates.test (hF : Approximates μ F f) (hG : Approximates μ G g)
    {Ω : Region} (φ : 𝓓(Ω, ℝ)) :
    Tendsto (fun n => ∫ x, φ x • (F n * G n) x ∂μ) atTop (𝓝 (∫ x, φ x • (f * g) x ∂μ)) := by
  have hφ := φ.continuous.memLp_top_of_hasCompactSupport φ.hasCompactSupport μ
  refine tendsto_integral_of_L1' _
    ((hF.mem.integrable_mul hG.mem).smul_of_top_right hφ).1
    (.of_forall fun n => ((hF.seq n).integrable_mul (hG.seq n)).smul_of_top_right hφ) ?_
  have h := ENNReal.Tendsto.const_mul (hF.product hG) (Or.inr hφ.2.ne)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) ?_
  intro n
  change eLpNorm (⇑φ • (F n * G n) - ⇑φ • (f * g)) 1 μ ≤ _
  rw [← smul_sub]
  exact eLpNorm_smul_le_mul_eLpNorm (p := ⊤) (q := 1) (r := 1)
    (((hF.seq n).1.mul (hG.seq n).1).sub (hF.mem.1.mul hG.mem.1)) hφ.1

def d (i : Fin 3) (f : X → 𝕜) (x : X) := fderiv ℝ f x (axis i)

theorem approximate (hf : LocalSobolev ⊤ 1 f) {R : ℝ} (hR : 0 < R) (i : Fin 3) :
    ∃ F : ℕ → X → 𝕜, (∀ n, ContDiff ℝ ∞ (F n)) ∧
      Approximates (volume.restrict (Metric.ball 0 R)) F f ∧
      Approximates (volume.restrict (Metric.ball 0 R)) (fun n => d i (F n))
        (derivative ⊤ (unitIndex i) f) := by
  have hm (a : Index) (ha : degree a ≤ 1) :
      MemLp (derivative ⊤ a f) 2 (volume.restrict (Metric.ball 0 R)) :=
    (hf.partial_local ha _ (subset_univ _) (isCompact_closedBall _ _)).mono_measure
      (Measure.restrict_mono_set _ Metric.ball_subset_closedBall)
  have h₀ : MemLp f 2 (volume.restrict (Metric.ball 0 R)) := by
    simpa only [derivative_zero] using hm 0 (by simp)
  have hw (a : Index) (ha : degree a ≤ 1) :
      HasWeakPartial (BallApprox.domain 0 R) a f (derivative ⊤ a f) :=
    HasWeakDeriv.restrict (hf.partial ha) le_top
  obtain ⟨F, hF, hD, h⟩ := balls_density (k := 1) (G := fun a => derivative ⊤ a f)
    (by norm_num) (by finiteness) hR h₀ hw hm
  have ha (a : Index) (ha : degree a ≤ 1) :
      Approximates (volume.restrict (Metric.ball 0 R))
        (fun n => directional (coordinateDirections a) (F n)) (derivative ⊤ a f) := by
    refine ⟨hm _ ha, fun n => (hD n a).2, ?_⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) (fun n => Finset.single_le_sum (f := fun b =>
        eLpNorm (directional (coordinateDirections b) (F n) - derivative ⊤ b f) 2
          (volume.restrict (Metric.ball 0 R))) (fun _ _ => zero_le) (mem_indices.mpr ha))
  refine ⟨F, hF, ?_, ?_⟩
  · simpa only [coordinateDirections_zero, directional, derivative_zero] using ha 0 (by simp)
  · simpa only [coordinateDirections_unit, directional] using! ha (unitIndex i) (by simp)

theorem classical_weak_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3)
    (Ω : Region) :
    HasWeakDeriv volume Ω [axis i] (f * g) (d i f * g + f * d i g) := by
  refine (hasWeakDeriv_of_contDiffOn (f := f * g) ((hf.mul hg).of_le (by simp)).contDiffOn
    (axis i)).congr EventuallyEq.rfl (.of_forall fun x => ?_)
  dsimp only
  rw [fderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  simp only [Pi.add_apply, Pi.mul_apply, d]
  ring

theorem weak_equation (hf : LocalSobolev ⊤ 1 f) (hg : LocalSobolev ⊤ 1 g) (i : Fin 3)
    {R : ℝ} (hR : 0 < R) (φ : 𝓓(BallApprox.domain (0 : X) R, ℝ)) :
    (∫ x, φ x • (derivative ⊤ (unitIndex i) f * g + f * derivative ⊤ (unitIndex i) g) x) =
      -(∫ x, testD [axis i] φ x • (f * g) x) := by
  obtain ⟨F, hF, h₁, h₂⟩ := approximate hf hR i
  obtain ⟨G, hG, k₁, k₂⟩ := approximate hg hR i
  let μ := volume.restrict (Metric.ball (0 : X) R)
  have hφ := φ.continuous.memLp_top_of_hasCompactSupport φ.hasCompactSupport μ
  rw [← test_integral_eq φ, ← test_integral_eq (testD [axis i] φ)]
  simp_rw [Pi.add_apply, smul_add]
  erw [integral_add ((h₂.mem.integrable_mul k₁.mem).smul_of_top_right hφ)
    ((h₁.mem.integrable_mul k₂.mem).smul_of_top_right hφ)]
  apply tendsto_nhds_unique ((h₂.test k₁ φ).add (h₁.test k₂ φ))
  refine (h₁.test k₁ (testD [axis i] φ)).neg.congr fun n => ?_
  have h := (classical_weak_mul (hF n) (hG n) i _).equation φ
  rw [← test_integral_eq φ, ← test_integral_eq (testD [axis i] φ)] at h
  simp only [Pi.add_apply, smul_add, List.length_singleton, pow_one, neg_one_smul] at h
  erw [integral_add (((h₂.seq n).integrable_mul (k₁.seq n)).smul_of_top_right hφ)
    (((h₁.seq n).integrable_mul (k₂.seq n)).smul_of_top_right hφ)] at h
  exact h.symm

end ScalarProduct

theorem LocalL2.mul_integrable {Ω : Region} (hf : LocalL2 Ω f) (hg : LocalL2 Ω g) :
    LocallyIntegrableOn (f * g) (Ω : Set X) volume :=
  (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).mpr fun K hK hc =>
    (hf K hK hc).integrable_mul (hg K hK hc)

/-- No global integrability of the unweighted factors is required. -/
theorem LocalSobolev.weak_mul (hf : LocalSobolev ⊤ 1 f) (hg : LocalSobolev ⊤ 1 g) (i : Fin 3) :
    HasWeakDeriv volume ⊤ [axis i] (f * g)
      (derivative ⊤ (unitIndex i) f * g + f * derivative ⊤ (unitIndex i) g) := by
  refine ⟨hf.localL2.mul_integrable hg.localL2,
    ((hf.partial_local (α := unitIndex i) (by simp)).mul_integrable hg.localL2).add
      (hf.localL2.mul_integrable (hg.partial_local (by simp))), fun φ => ?_⟩
  obtain ⟨r, hr⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_ball (0 : X)
  let R := max r 1
  let ψ : 𝓓(BallApprox.domain (0 : X) R, ℝ) :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, hr.trans (Metric.ball_subset_ball (le_max_left _ _))⟩
  have h := ScalarProduct.weak_equation hf hg i (show 0 < R by unfold R; positivity) ψ
  have he : ⇑(testD [axis i] ψ) = ⇑(testD [axis i] φ) := by
    rw [← directional_testD, ← directional_testD]
    rfl
  rw [he] at h
  rw [List.length_singleton, pow_one, neg_one_smul]
  exact h

end Curvature.Weighted
