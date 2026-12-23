import Curvature.Aggregation.LevelEstimate.Theorem

/-!
# Absolute convergence in the level estimate

For Lemma `opt:level`. Under the hypotheses of the estimate the function `F(v) = ∫ e^{iλv} q(λ) dλ`
is bounded and continuous. The integral over `Z` which defines `B(v)` converges absolutely at every
level, and `B` is integrable. So every integral in the statement converges absolutely.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology InnerProductSpace Real ComplexConjugate
noncomputable section

namespace Curvature.Aggregation.LevelEstimate

open Fourier.ProductL2 (slice coe_slice stronglyMeasurable_slice)

/-- The function of a frequency band. -/
theorem band_function (j : ℕ) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Icc ((2:ℝ) ^ j) (2 ^ (j + 1))))) :
    (∀ v : ℝ, IntegrableOn (fun l : ℝ => Complex.exp (Complex.I * l * v) * q l)
        (Icc ((2:ℝ) ^ j) (2 ^ (j + 1)))) ∧
      (Continuous fun v : ℝ =>
        ∫ l in Icc ((2:ℝ) ^ j) (2 ^ (j + 1)), Complex.exp (Complex.I * l * v) * q l) ∧
      ∃ C : ℝ, ∀ v : ℝ,
        ‖∫ l in Icc ((2:ℝ) ^ j) (2 ^ (j + 1)), Complex.exp (Complex.I * l * v) * q l‖ ≤ C := by
  have hq₁ : IntegrableOn q (Icc ((2:ℝ) ^ j) (2 ^ (j + 1))) := hq.integrable one_le_two
  have hc (v : ℝ) : Continuous fun l : ℝ => Complex.exp (Complex.I * l * v) := by fun_prop
  refine ⟨fun v => hq₁.bdd_mul (hc v).aestronglyMeasurable
    (.of_forall fun l => (norm_phase l v).le),?_,∫ l in Icc ((2:ℝ) ^ j) (2 ^ (j + 1)), ‖q l‖,
    fun v => ?_⟩
  · have h₁ : (fun v : ℝ => ∫ l in Icc ((2:ℝ) ^ j) (2 ^ (j + 1)),
        Complex.exp (Complex.I * l * v) * q l) =
          trans ((Icc ((2:ℝ) ^ j) (2 ^ (j + 1))).indicator q) := funext fun v => by
      rw [trans,← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (.of_forall fun l => ?_)
      by_cases hl : l ∈ Icc ((2:ℝ) ^ j) (2 ^ (j + 1))
      · simp only [indicator_of_mem hl]
        rw [mul_right_comm]
      · simp only [indicator_of_notMem hl,mul_zero]
    rw [h₁]
    exact trans_continuous (hq₁.integrable_indicator measurableSet_Icc)
  · refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_mul,norm_phase,one_mul]

section Pairing

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [SFinite ν] [SeparableSpace (Lp ℝ 2 ν)]
    {E : ℝ} {W s s' : ℝ × Z → ℂ}

/-- The pairing of a coefficient with a Borel test. -/
theorem test_pairing (hE : 0 ≤ E) (hW : Measurable W)
    (hWE : ∀ v, eLpNorm (fun z => W (v,z)) 2 ν ≤ ENNReal.ofReal E) (h : Test ν s s') :
    (∀ v, Integrable (fun z => W (v,z) * conj (s (v,z))) ν) ∧
      Integrable fun v => ∫ z, W (v,z) * conj (s (v,z)) ∂ν := by
  have hmem (v : ℝ) : MemLp (fun z => W (v,z)) 2 ν :=
    ⟨(hW.comp measurable_prodMk_left).aestronglyMeasurable,(hWE v).trans_lt ENNReal.ofReal_lt_top⟩
  have hn (v : ℝ) : ‖slice ν W v‖ ≤ E := by
    rw [← ENNReal.ofReal_le_ofReal_iff hE,ofReal_norm,Lp.enorm_def,
      eLpNorm_congr_ae (coe_slice (hmem v))]
    exact hWE v
  have h₁ (v : ℝ) : (fun z => ⟪slice ν s v z,slice ν W v z⟫_ℂ) =ᵐ[ν]
      fun z => W (v,z) * conj (s (v,z)) := by
    filter_upwards [coe_slice (h.memLp v),coe_slice (hmem v)] with z h₃ h₄
    rw [h₃,h₄,RCLike.inner_apply]
  have h₂ : (fun v => ∫ z, W (v,z) * conj (s (v,z)) ∂ν) =
      fun v => ⟪slice ν s v,slice ν W v⟫_ℂ := funext fun v => by
    rw [L2.inner_def,integral_congr_ae (h₁ v)]
  refine ⟨fun v => (L2.integrable_inner (𝕜 := ℂ) (slice ν s v) (slice ν W v)).congr (h₁ v),?_⟩
  rw [h₂]
  obtain ⟨K,hK⟩ := h.slice_bounded
  obtain ⟨R,hR⟩ := h.slice_support
  have hm : StronglyMeasurable fun v => ⟪slice ν s v,slice ν W v⟫_ℂ :=
    (stronglyMeasurable_slice ν h.meas.stronglyMeasurable).inner
      (stronglyMeasurable_slice ν hW.stronglyMeasurable)
  have h₃ : IntegrableOn (fun v => ⟪slice ν s v,slice ν W v⟫_ℂ) (Icc (-R) R) volume :=
    Measure.integrableOn_of_bounded (M := K * E)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) hm.aestronglyMeasurable
      (.of_forall fun v => (norm_inner_le_norm _ _).trans
        (mul_le_mul (hK v) (hn v) (norm_nonneg _) ((norm_nonneg _).trans (hK 0))))
  refine h₃.integrable_of_forall_notMem_eq_zero fun v hv => ?_
  rw [hR v (lt_of_not_ge fun h => hv (abs_le.mp h)),inner_zero_left]

end Pairing

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] {S : ℝ}

/-- The integrals in Lemma `opt:level` converge absolutely. -/
theorem level_integrable {E : ℝ} (hE : 0 ≤ E) {W : ℝ × (ℝ × Y) → ℂ} (hW : Measurable W)
    (hWE : ∀ v, eLpNorm (fun z => W (v,z)) 2 ((volume.restrict (Icc (0:ℝ) S)).prod volume) ≤
      ENNReal.ofReal E)
    {s s' : ℝ × (ℝ × Y) → ℂ} (hs : ContinuousOn s {p | p.2.1 ∈ Icc (0:ℝ) S})
    (hs' : ContinuousOn s' {p | p.2.1 ∈ Icc (0:ℝ) S})
    (hd : ∀ v (z : ℝ × Y), z.1 ∈ Icc (0:ℝ) S → HasDerivAt (fun v => s (v,z)) (s' (v,z)) v)
    (hc : ∃ R : ℝ, ∀ v (z : ℝ × Y), z.1 ∈ Icc (0:ℝ) S → (R < |v| ∨ R < ‖z.2‖) → s (v,z) = 0)
    (j : ℕ) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Icc ((2:ℝ) ^ j) (2 ^ (j + 1))))) :
    (∀ v : ℝ, IntegrableOn (fun l : ℝ => Complex.exp (Complex.I * l * v) * q l)
        (Icc ((2:ℝ) ^ j) (2 ^ (j + 1)))) ∧
      (∀ v, Integrable (fun z => W (v,z) * conj (s (v,z)))
        ((volume.restrict (Icc (0:ℝ) S)).prod volume)) ∧
      Integrable fun v : ℝ =>
        (∫ l in Icc ((2:ℝ) ^ j) (2 ^ (j + 1)), Complex.exp (Complex.I * l * v) * q l) *
          ∫ z, W (v,z) * conj (s (v,z)) ∂((volume.restrict (Icc (0:ℝ) S)).prod volume) := by
  set ν : Measure (ℝ × Y) := (volume.restrict (Icc (0:ℝ) S)).prod volume
  letI : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have hz : ∀ᵐ z ∂ν, z.1 ∈ Icc (0:ℝ) S :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  obtain ⟨h₁,h₂⟩ := test_pairing (ν := ν) hE hW hWE (test_of_continuous hs hs' hd hc)
  have h₃ (v : ℝ) : (fun z => W (v,z) * conj ((closedPart Y S).indicator s (v,z))) =ᵐ[ν]
      fun z => W (v,z) * conj (s (v,z)) := by
    filter_upwards [hz] with z hz
    rw [indicator_of_mem (show (v,z) ∈ closedPart Y S from hz)]
  obtain ⟨h₄,h₅,C,hC⟩ := band_function j hq
  refine ⟨h₄,fun v => (h₁ v).congr (h₃ v),?_⟩
  simp only [fun v => integral_congr_ae (h₃ v)] at h₂
  exact h₂.bdd_mul h₅.aestronglyMeasurable (.of_forall hC)

end Curvature.Aggregation.LevelEstimate
