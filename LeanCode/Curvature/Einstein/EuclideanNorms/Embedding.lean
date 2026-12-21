import Curvature.Einstein.EuclideanNorms.Basic

/-!
# The supremum norm of the continuous representative

For `st:fd029-1:euclidean-norms`, the bounded representative is
unique even among all continuous representatives. The difference
estimate expresses continuity for the stated multi-index norm.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions BoundedContinuousFunction
noncomputable section

namespace Curvature.Weighted

open Sobolev (HasWeakPartial HasWeakDeriv integrable_test_smul)

variable {E : Type*} [NormedAddCommGroup E] {Ω : Region} {s : ℕ} {f g : X → E}

section Difference

variable [NormedSpace ℝ E] [CompleteSpace E]

theorem MemSobolev.sub (hf : MemSobolev Ω s f) (hg : MemSobolev Ω s g) :
    MemSobolev Ω s (f - g) := by
  let d := fun α : JetIndex s => derivative Ω α.val f - derivative Ω α.val g
  have hd (α : JetIndex s) : HasWeakPartial Ω α.val (f-g) (d α) := by
    have hu := hf.1.weak α
    have hv := hg.1.weak α
    refine ⟨hu.source.sub hv.source,hu.target.sub hv.target,fun φ => ?_⟩
    simp only [d,Pi.sub_apply,smul_sub,
      integral_sub (integrable_test_smul hu.target φ) (integrable_test_smul hv.target φ),
      integral_sub (integrable_test_smul hu.source _) (integrable_test_smul hv.source _)]
    exact congrArg₂ (· - ·) (HasWeakDeriv.equation hu φ) (HasWeakDeriv.equation hv φ)
  have hm (α : JetIndex s) : MemLp (d α) 2 (vol Ω) :=
    (show MemLp (derivative Ω α.val f) 2 (vol Ω) from
      ⟨(hf.1.derivative_local α).aestronglyMeasurable,unweightedNorm_finite_iff.mp hf.2 α⟩).sub
      ⟨(hg.1.derivative_local α).aestronglyMeasurable,unweightedNorm_finite_iff.mp hg.2 α⟩
  refine ⟨⟨fun C hC hc => (hf.1.localL2 C hC hc).sub (hg.1.localL2 C hC hc),
    fun α => ⟨d α,fun _ hC _ => (hm α).mono_measure (Measure.restrict_mono hC le_rfl),
      hd α⟩⟩,unweightedNorm_finite_iff.mpr fun α => ?_⟩
  rw [eLpNorm_congr_ae (derivative_unique (hd α))]
  exact (hm α).2

end Difference

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem MemSobolev.bounded_representative (hf : MemSobolev ⊤ 2 f) :
    ∃! u : X →ᵇ E, (u : X → E) =ᵐ[volume] f := by
  obtain ⟨u,hc,he,hb⟩ := hf.exists_continuous_two
  have ht := ENNReal.mul_lt_top C₂_lt_top hf.2
  have hu (x) : ‖u x‖ ≤ (C₂ * unweightedNorm ⊤ 2 f).toReal := by
    simpa only [toReal_enorm] using ENNReal.toReal_mono ht.ne (hb x)
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup u hc _ hu,he,fun v hv => ?_⟩
  exact BoundedContinuousFunction.ext (congrFun ((v.continuous.ae_eq_iff_eq volume hc).mp
    (hv.trans he.symm)))

theorem MemSobolev.bounded_norm (hf : MemSobolev ⊤ 2 f)
    {u : X →ᵇ E} (hu : (u : X → E) =ᵐ[volume] f) :
    ‖u‖ ≤ C₂.toReal * (unweightedNorm ⊤ 2 f).toReal := by
  have h := hf.congr (ae_restrict_of_ae hu.symm)
  have he := h.1.unweighted_congr (ae_restrict_of_ae hu)
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  have hb := h.continuous_two_bound u.continuous x
  rw [he] at hb
  simpa only [toReal_enorm,ENNReal.toReal_mul] using
    ENNReal.toReal_mono (ENNReal.mul_lt_top C₂_lt_top hf.2).ne hb

theorem MemSobolev.bounded_distance (hf : MemSobolev ⊤ 2 f) (hg : MemSobolev ⊤ 2 g)
    {u v : X →ᵇ E} (hu : (u : X → E) =ᵐ[volume] f) (hv : (v : X → E) =ᵐ[volume] g) :
    dist u v ≤ C₂.toReal * (unweightedNorm ⊤ 2 (f-g)).toReal := by
  letI := FiniteDimensional.complete ℝ E
  rw [dist_eq_norm]
  exact (hf.sub hg).bounded_norm (u := u-v) (hu.sub hv)

end Curvature.Weighted
