import Curvature.Measure.Mollifier.Weak
import Curvature.Sobolev.SchwartzCoordinates

/-!
# Multiplication of weak derivatives by a smooth cutoff

Part 1, Lemma 4.19 (`sc:fourier:density`), part (e). The coefficient
needs to be smooth only in the open set where the equation holds.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology Distributions

namespace Curvature.Sobolev

section
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [OpensMeasurableSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens V} {f g : V → E} {η : V → ℝ} {μ : Measure V} {v : V}

/-- Local integrability of each of the three product terms. -/
theorem locallyIntegrableOn_smul (h : LocallyIntegrableOn f Ω μ) (hc : ContinuousOn η Ω) :
    LocallyIntegrableOn (fun x ↦ η x • f x) Ω μ := by
  apply (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).mpr
  intro K hK hk
  exact (h.integrableOn_compact_subset hK hk).continuousOn_smul (hc.mono hK) hk

theorem HasWeakDeriv.mul_cutoff (h : HasWeakDeriv μ Ω [v] f g)
    (hη : ContDiffOn ℝ ∞ η Ω) :
    HasWeakDeriv μ Ω [v] (fun x ↦ η x • f x)
      (fun x ↦ η x • g x + fderiv ℝ η x v • f x) := by
  have hc : ContinuousOn (fun x ↦ fderiv ℝ η x v) Ω :=
    (hη.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply continuousOn_const
  have ha := locallyIntegrableOn_smul h.source hη.continuousOn
  have hb := locallyIntegrableOn_smul h.target hη.continuousOn
  have hd := locallyIntegrableOn_smul h.source hc
  refine ⟨ha, hb.add hd, fun φ ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := (test_zero_extension (φ.contDiff.contDiffOn.mul hη)
    φ.hasCompactSupport φ.tsupport_subset (fun x _ hx ↦ by
      simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul])).exists
  have h₁ : (∫ x, ψ x • g x ∂μ) = ∫ x, φ x • (η x • g x) ∂μ := by
    rw [← test_integral_eq ψ, ← test_integral_eq φ (fun x ↦ η x • g x)]
    apply setIntegral_congr_fun Ω.isOpen.measurableSet
    intro x hx
    dsimp only
    rw [hψ hx, mul_smul]
  have h₂ : (∫ x, testD [v] ψ x • f x ∂μ) =
      (∫ x, φ x • (fderiv ℝ η x v • f x) ∂μ) +
        ∫ x, testD [v] φ x • (η x • f x) ∂μ := by
    rw [← integral_add (integrable_test_smul hd φ) (integrable_test_smul ha (testD [v] φ))]
    have hs : ∀ x ∉ (Ω : Set V), φ x • (fderiv ℝ η x v • f x) +
        testD [v] φ x • (η x • f x) = 0 := by
      intro x hx
      have hz (θ : 𝓓(Ω, ℝ)) : θ x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (θ.tsupport_subset hm))
      rw [hz φ, hz (testD [v] φ), zero_smul, zero_smul, add_zero]
    rw [← test_integral_eq (testD [v] ψ), ← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
    apply setIntegral_congr_fun Ω.isOpen.measurableSet
    intro x hx
    have hu := Ω.isOpen.mem_nhds hx
    have he := (hψ.eventuallyEq_of_mem hu).fderiv_eq (𝕜 := ℝ)
    dsimp only
    change fderiv ℝ ψ x = fderiv ℝ ((φ : V → ℝ) * η) x at he
    rw [testD_cons, testD_nil, testD_cons, testD_nil, he,
      fderiv_mul (φ.contDiff.differentiable (by simp) x)
        ((hη.contDiffAt hu).differentiableAt (by simp)),
      add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, add_smul, mul_smul,
      mul_comm (η x), mul_smul]
  simp_rw [smul_add]
  rw [integral_add (integrable_test_smul hb φ) (integrable_test_smul hd φ),
    ← h₁, h.equation ψ, h₂]
  simp only [List.length_singleton, pow_one, neg_smul, one_smul]
  abel

end

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens (Domain d)} {f : Domain d → E} {G : Domain d → Gradient d E}
    {η : Domain d → ℝ}

theorem HasWeakGradient.mul_cutoff (h : HasWeakGradient Ω f G)
    (hη : ContDiffOn ℝ ∞ η Ω) :
    HasWeakGradient Ω (fun x ↦ η x • f x) (fun x ↦ WithLp.toLp 2 fun j ↦
      η x • G x j + fderiv ℝ η x (axis j) • f x) :=
  ⟨locallyIntegrableOn_smul h.1 hη.continuousOn, fun j ↦ (h.2 j).mul_cutoff hη⟩

end Curvature.Sobolev
