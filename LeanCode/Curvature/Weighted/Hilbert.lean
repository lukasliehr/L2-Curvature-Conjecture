import Curvature.Weighted.Identification

/-!
# Weighted Hilbert spaces over the real or complex numbers

Lemma 5.12, `st:weighted:complete`. Scalar restriction provides the
underlying real module for compact tests. The inner product keeps the
original field and is written with the linear argument first.
-/

open Filter MeasureTheory Set TopologicalSpace Module
open scoped ENNReal Topology

noncomputable section

namespace Curvature.Weighted

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {Ω U : Region} {s : ℕ} {δ : ℝ}

/-- The real scalar action used by the Hilbert-space presentation is
the prescribed one for any compatible scalar tower. -/
theorem real_action [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] :
    NormedSpace.restrictScalars ℝ 𝕜 E = (inferInstance : NormedSpace ℝ E) :=
  NormedSpace.restrictScalars_eq ℝ 𝕜

theorem finite_dimensional_hilbert [FiniteDimensional 𝕜 E] (Ω : Region) (s : ℕ) (δ : ℝ) :
    letI := NormedSpace.restrictScalars ℝ 𝕜 E
    letI : SMulCommClass ℝ 𝕜 E := IsScalarTower.to_smulCommClass
    Nonempty (InnerProductSpace 𝕜 (Hs 𝕜 E Ω s δ)) ∧ CompleteSpace (Hs 𝕜 E Ω s δ) := by
  letI := NormedSpace.restrictScalars ℝ 𝕜 E
  letI := FiniteDimensional.complete 𝕜 E
  exact ⟨⟨inferInstance⟩, inferInstance⟩

variable [NormedSpace ℝ E] [SMulCommClass ℝ 𝕜 E] [CompleteSpace E]

theorem pairing_integral (u v : Hs 𝕜 E Ω s δ) :
    pairing 𝕜 u v = ∑ α : JetIndex s, ∫ x in (Ω : Set X),
      inner 𝕜 (weightedPartial Ω δ α.val (Hs.repr v) x)
        (weightedPartial Ω δ α.val (Hs.repr u) x) := by
  change inner 𝕜 v.val u.val = _
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Hs.weighted_eq u α, Hs.weighted_eq v α] with x hu hv
  rw [hu, hv]

/-- Every weak derivative of a norm-convergent family converges as an
actual unweighted L² class on each relatively compact open subset. -/
theorem complete_and_local_limit (hU : closure (U : Set X) ⊆ Ω)
    (hc : IsCompact (closure (U : Set X))) :
    CompleteSpace (Hs 𝕜 E Ω s δ) ∧
    ∀ α : JetIndex s, ∃ P : Hs 𝕜 E Ω s δ →L[𝕜] Slot U E,
      (∀ u, ⇑(P u) =ᵐ[vol U] derivative Ω α.val (Hs.repr u)) ∧
      ∀ (u : ℕ → Hs 𝕜 E Ω s δ) v, Tendsto u atTop (𝓝 v) →
        Tendsto (fun n => P (u n)) atTop (𝓝 (P v)) :=
  ⟨inferInstance, fun α => ⟨Hs.localPartial hU hc α, Hs.localPartial_ae hU hc α,
    fun _ _ => Hs.tendsto_localPartial hU hc α⟩⟩

end Curvature.Weighted
