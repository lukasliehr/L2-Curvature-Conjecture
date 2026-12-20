import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integral of one continuous partial derivative

Part 4, Lemma 18.4 (`st:fd020-1:compact-partial`). The original function
needs only compact support and a derivative in the specified direction.
Only the derivative is integrated over the ambient space. The original
function is integrated on individual lines, where differentiability gives
continuity. Orthogonal splitting works also in ambient dimension one.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace Curvature.Wave

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} {g h : E → ℝ}

/-- The line derivative vanishes wherever the function is locally zero. -/
theorem compactSupport_of_lineDeriv (hg : HasCompactSupport g)
    (hd : ∀ x, HasLineDerivAt ℝ g (h x) x v) : HasCompactSupport h := by
  apply HasCompactSupport.of_support_subset_isCompact hg
  intro x hx
  by_contra ho
  have hz : HasLineDerivAt ℝ (0 : E → ℝ) 0 x v := hasDerivAt_const _ _
  exact hx ((hd x).unique (hz.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp ho)))

/-- The derivative integral on every parallel line is zero. -/
theorem integral_line_zero (hv : ‖v‖ = 1) (hg : HasCompactSupport g)
    (hh : Continuous h) (hd : ∀ x, HasLineDerivAt ℝ g (h x) x v) (y : E) :
    (∫ t : ℝ, h (t • v + y)) = 0 := by
  let L : ℝ → E := fun t ↦ t • v + y
  have hi : Isometry L := by
    refine (isometry_add_right y).comp (Isometry.of_dist_eq ?_)
    intro t s
    simp [dist_eq_norm, ← sub_smul, norm_smul, hv]
  have hline (t : ℝ) : HasDerivAt (g ∘ L) ((h ∘ L) t) t := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simpa only [Function.comp_apply, L, add_smul, add_right_comm _ _ y]
      using (hasLineDerivAt_iff_isLittleO_nhds_zero.mp (hd (L t)))
  have hgc : Continuous (g ∘ L) := continuous_iff_continuousAt.mpr fun t ↦
    (hline t).continuousAt
  have hh' := compactSupport_of_lineDeriv hg hd
  exact integral_eq_zero_of_hasDerivAt_of_integrable hline
    ((hh.comp hi.continuous).integrable_of_hasCompactSupport
      (hh'.comp_isClosedEmbedding hi.isClosedEmbedding))
    (hgc.integrable_of_hasCompactSupport (hg.comp_isClosedEmbedding hi.isClosedEmbedding))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Fubini in the unit direction and its orthogonal complement. -/
theorem integral_compact_directional (hv : ‖v‖ = 1) (hg : HasCompactSupport g)
    (hh : Continuous h) (hd : ∀ x, HasLineDerivAt ℝ g (h x) x v) :
    Integrable h volume ∧ (∫ x, h x) = 0 := by
  let K := ℝ ∙ v
  let e : ℝ ≃ₗᵢ[ℝ] K := LinearIsometryEquiv.toSpanUnitSingleton v hv
  let L : ℝ × Kᗮ ≃ᵐ E :=
    (e.toMeasurableEquiv.prodCongr (MeasurableEquiv.refl Kᗮ)).trans
      ((MeasurableEquiv.toLp 2 (K × Kᗮ)).trans K.orthogonalDecomposition.symm.toMeasurableEquiv)
  have hL : MeasurePreserving L (volume.prod volume) volume :=
    K.orthogonalDecomposition.symm.measurePreserving.comp
      ((WithLp.volume_preserving_toLp K Kᗮ).comp
        (e.measurePreserving.prod (MeasurePreserving.id volume)))
  have hi : Integrable h volume :=
    hh.integrable_of_hasCompactSupport (compactSupport_of_lineDeriv hg hd)
  refine ⟨hi, ?_⟩
  rw [← hL.integral_comp' h, integral_prod_symm (fun p ↦ h (L p)) (hL.integrable_comp_of_integrable hi)]
  exact integral_eq_zero_of_ae (.of_forall fun y ↦ integral_line_zero hv hg hh hd (y : E))

/-- The coordinate specialization, with no hypotheses on any other partial. -/
theorem integral_compact_partial {m : ℕ} (i : Fin m)
    {g h : EuclideanSpace ℝ (Fin m) → ℝ} (hg : HasCompactSupport g)
    (hh : Continuous h)
    (hd : ∀ x, HasLineDerivAt ℝ g (h x) x (EuclideanSpace.single i 1)) :
    Integrable h volume ∧ (∫ x, h x) = 0 :=
  integral_compact_directional (by simp) hg hh hd

end Curvature.Wave
