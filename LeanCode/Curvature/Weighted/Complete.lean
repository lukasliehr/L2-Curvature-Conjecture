import Curvature.Weighted.Classes

/-!
# Hilbert structure and local convergence

Lemma 5.12, `st:weighted:complete`. On each relatively compact open
subset the restriction of any weak derivative is a bounded linear map
from the actual graph space into the unweighted L² space.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions

noncomputable section

namespace Curvature.Weighted

section Hilbert

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedSpace ℝ E] [SMulCommClass ℝ 𝕜 E] {Ω : Region} {s : ℕ} {δ : ℝ}

/-- The inner product in the manuscript is linear in its first slot. -/
def pairing (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (u v : Hs 𝕜 E Ω s δ) : 𝕜 := inner 𝕜 v u

theorem pairing_smul (c : 𝕜) (u v : Hs 𝕜 E Ω s δ) :
    pairing 𝕜 (c • u) v = c * pairing 𝕜 u v :=
  inner_smul_right (𝕜 := 𝕜) v u c

theorem pairing_self (u : Hs 𝕜 E Ω s δ) :
    pairing 𝕜 u u = (‖u‖ : 𝕜) ^ 2 := by
  rw [pairing, inner_self_eq_norm_sq_to_K]

/-- Concrete Euclidean arrays have both the inherited inner product and
the complete metric, even when the target has no coordinates. -/
theorem array_hilbert (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (Ω : Region) (s : ℕ) (δ : ℝ) :
    Nonempty (InnerProductSpace 𝕜 (Hs 𝕜 (Weighted.Array 𝕜 n) Ω s δ)) ∧
    CompleteSpace (Hs 𝕜 (Weighted.Array 𝕜 n) Ω s δ) :=
  ⟨⟨inferInstance⟩, inferInstance⟩

theorem real_hilbert (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω : Region) (s : ℕ) (δ : ℝ) :
    Nonempty (InnerProductSpace ℝ (Hs ℝ E Ω s δ)) ∧ CompleteSpace (Hs ℝ E Ω s δ) :=
  ⟨⟨inferInstance⟩, inferInstance⟩

end Hilbert

namespace Hs

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] {Ω U : Region} {s : ℕ} {δ : ℝ}
    (hU : closure (U : Set X) ⊆ Ω) (hc : IsCompact (closure (U : Set X)))

include hU hc in
/-- The two assumptions on the closure suffice also when `U` is empty. -/
theorem restricted_mem (u : Hs 𝕜 E Ω s δ) (α : JetIndex s) :
    MemLp (unweight δ α.val (u.val α)) 2 (vol U) :=
  (unweight_local _ _ _ _ hU hc).mono_measure (Measure.restrict_mono_set _ subset_closure)

def onRegion (α : JetIndex s) (u : Hs 𝕜 E Ω s δ) : Slot U E :=
  (restricted_mem hU hc u α).toLp _

theorem onRegion_ae (α : JetIndex s) (u : Hs 𝕜 E Ω s δ) :
    ⇑(onRegion hU hc α u) =ᵐ[vol U] unweight δ α.val (u.val α) :=
  (restricted_mem hU hc u α).coeFn_toLp

theorem onRegion_derivative [CompleteSpace E] (α : JetIndex s) (u : Hs 𝕜 E Ω s δ) :
    ⇑(onRegion hU hc α u) =ᵐ[vol U] derivative Ω α.val (repr u) :=
  (onRegion_ae hU hc α u).trans
    (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hU) (derivative_eq u α).symm)

theorem onRegion_bound (α : JetIndex s) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x ∈ (U : Set X), (factor δ α.val x)⁻¹ ≤ C) (u : Hs 𝕜 E Ω s δ) :
    ‖onRegion hU hc α u‖ ≤ C * ‖u‖ := by
  have hd : ∀ᵐ x ∂vol U, ‖onRegion hU hc α u x‖ ≤ C * ‖u.val α x‖ := by
    filter_upwards [self_mem_ae_restrict U.isOpen.measurableSet,
      onRegion_ae hU hc α u] with x hx he
    rw [he, unweight, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (factor_pos _ _ _).le)]
    exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)
  have he := (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hd 2).trans
    (mul_le_mul_right (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume
      (subset_closure.trans hU))) _)
  have ht := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C)) (Lp.eLpNorm_ne_top (u.val α))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u.val α) hC)
  rw [Lp.norm_def, Lp.norm_def]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ht he

/-- Bounded restriction of any unweighted weak derivative. -/
def localPartial (α : JetIndex s) : Hs 𝕜 E Ω s δ →L[𝕜] Slot U E := by
  let L : Hs 𝕜 E Ω s δ →ₗ[𝕜] Slot U E :=
    { toFun := onRegion hU hc α
      map_add' := by
        intro u v
        apply Lp.ext
        have h := ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hU)
          (Lp.coeFn_add (u.val α) (v.val α))
        filter_upwards [onRegion_ae hU hc α (u + v), onRegion_ae hU hc α u,
          onRegion_ae hU hc α v, h,
          Lp.coeFn_add (onRegion hU hc α u) (onRegion hU hc α v)] with x hx hu hv he ha
        rw [hx, ha, Pi.add_apply, hu, hv]
        change (factor δ α.val x)⁻¹ • (u.val α + v.val α) x = _
        rw [he, Pi.add_apply, smul_add]
        rfl
      map_smul' := by
        intro c u
        apply Lp.ext
        have h := ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hU)
          (Lp.coeFn_smul c (u.val α))
        rw [RingHom.id_apply]
        filter_upwards [onRegion_ae hU hc α (c • u), onRegion_ae hU hc α u, h,
          Lp.coeFn_smul c (onRegion hU hc α u)] with x hx hu he ha
        rw [hx, ha, Pi.smul_apply, hu]
        change (factor δ α.val x)⁻¹ • (c • u.val α) x = _
        rw [he, Pi.smul_apply, smul_comm]
        rfl }
  have hB := hc.bddAbove_image (invFactor_continuous δ α.val).continuousOn
  exact L.mkContinuous (max 0 hB.choose) (onRegion_bound hU hc α (le_max_left _ _)
    (fun x hx => le_max_of_le_right (hB.choose_spec ⟨x, subset_closure hx, rfl⟩)))

theorem localPartial_ae [CompleteSpace E] (α : JetIndex s) (u : Hs 𝕜 E Ω s δ) :
    ⇑(localPartial hU hc α u) =ᵐ[vol U] derivative Ω α.val (repr u) :=
  onRegion_derivative hU hc α u

/-- Convergence in the graph norm implies convergence in the local L² class
of each weak derivative, including the input at order zero. -/
theorem tendsto_localPartial (α : JetIndex s) {A : Type*} {l : Filter A}
    {u : A → Hs 𝕜 E Ω s δ} {v : Hs 𝕜 E Ω s δ} (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun n => localPartial hU hc α (u n)) l (𝓝 (localPartial hU hc α v)) :=
  (localPartial hU hc α).continuous.continuousAt.tendsto.comp hu

end Hs
end Curvature.Weighted
