import Curvature.Coulomb.Setting
import Curvature.Terminal.BufferWindow.Lengths

/-!
# The slice hypotheses under isometries

For `st:fd198-2:buffer-data`. An isometry `e : M → N` of Riemannian three-manifolds pulls back the
hypotheses (S), (K), (E) of a slice with the same constants. A compact smooth test on M is the
pullback of one on N, and both norms agree. The Ricci norm is invariant. For (E) take the inverse
images of the compact sets and pull back the cutoffs.
-/

open Filter MeasureTheory Module Set IsManifold Manifold Function
open scoped ENNReal ContDiff Topology Manifold
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.BufferWindow

open Coulomb (Exhaustion IsExhausted IsRicci IsSobolev differential length)
open Harmonic (X volumeMeasure)

local notation "I" => 𝓘(ℝ,X)

/-! ### The Borel structure -/

section Borel

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
    [SecondCountableTopology N] {h : BilinearField 𝓘(ℝ,X) N} {hh : IsRiemannian 𝓘(ℝ,X) h}
    {m m' : MeasurableSpace N} {hm : @BorelSpace N _ m} {hm' : @BorelSpace N _ m'} {C : ℝ}

/-- The Borel structure is determined by the topology, so the slice hypotheses do not depend on the
way in which it is given. -/
theorem slice_borel : (@IsSobolev N _ _ _ h hh m hm _ C ↔ @IsSobolev N _ _ _ h hh m' hm' _ C) ∧
    (@IsRicci N _ _ _ h hh m hm _ C ↔ @IsRicci N _ _ _ h hh m' hm' _ C) ∧
    (@IsExhausted N _ _ _ h hh m hm _ C ↔ @IsExhausted N _ _ _ h hh m' hm' _ C) := by
  obtain rfl : m = m' := hm.measurable_eq.trans hm'.measurable_eq.symm
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

end Borel

/-! ### Isometries -/

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace X M]
    [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ M] [IsManifold 𝓘(ℝ,X) ∞ N]
    (e : Diffeomorph 𝓘(ℝ,X) 𝓘(ℝ,X) M N ∞) {g : BilinearField 𝓘(ℝ,X) M}
    {h : BilinearField 𝓘(ℝ,X) N} (hg : IsRiemannian 𝓘(ℝ,X) g) (hh : IsRiemannian 𝓘(ℝ,X) h)
    (he : inducedField 𝓘(ℝ,X) 𝓘(ℝ,X) e h = g)

include he

/-- An isometry preserves the length of the differential of a function. -/
theorem differential_length {f : N → ℝ} (hf : MDifferentiable I 𝓘(ℝ,ℝ) f) (p : M) :
    length hg (differential (f ∘ e)) p = length hh (differential f) (e p) :=
  (Coulomb.length_gradient hg _ p).trans ((gradient_length e hg hh he hf p).trans
    (Coulomb.length_gradient hh f (e p)).symm)

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]

/-- An isometry preserves the norms of functions. -/
theorem norm_pull (f : N → ℝ) (p : ℝ≥0∞) :
    eLpNorm (f ∘ e) p (volumeMeasure hg) = eLpNorm f p (volumeMeasure hh) := by
  have hv : (volumeMeasure hg).map e = volumeMeasure hh :=
    IsometricPullback.volume_pushforward e hg hh he (EuclideanSpace.basisFun (Fin 3) ℝ)
  have hm : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [← hv,hm.eLpNorm_map_measure]

/-- An isometry preserves the norms of the differential of a function. -/
theorem differential_norm {f : N → ℝ} (hf : MDifferentiable I 𝓘(ℝ,ℝ) f) (p : ℝ≥0∞) :
    eLpNorm (length hg (differential (f ∘ e))) p (volumeMeasure hg) =
      eLpNorm (length hh (differential f)) p (volumeMeasure hh) := by
  rw [← norm_pull e hg hh he]
  exact congrArg (fun f => eLpNorm f p _) (funext (differential_length e hg hh he hf))

/-- Hypothesis (K) under an isometry. -/
theorem ricci_pull {K : ℝ} (hK : IsRicci hh K) : IsRicci hg K := by
  rw [IsRicci,← hg.tensorL2_ricci,IsometricPullback.ricci_size e hg hh he 0,hh.tensorL2_ricci]
  exact hK

variable [T2Space M] [T2Space N]

/-- Hypothesis (S) under an isometry. -/
theorem sobolev_pull {C : ℝ} (hC : IsSobolev hh C) : IsSobolev hg C := by
  refine (Coulomb.isSobolev_iff hg hC.1).mpr fun v => ?_
  have hs : ContMDiff I 𝓘(ℝ,ℝ) ∞ (v.val ∘ e.symm) := v.property.1.comp e.symm.contMDiff
  have hc : HasCompactSupport (v.val ∘ e.symm) :=
    v.property.2.comp_homeomorph e.symm.toHomeomorph
  have hv := (Coulomb.isSobolev_iff hh hC.1).mp hC ⟨v.val ∘ e.symm,hs,hc⟩
  have h₀ : (v.val ∘ e.symm) ∘ e = v.val := funext fun p => congrArg v.val (e.symm_apply_apply p)
  rw [← norm_pull e hg hh he,← differential_norm e hg hh he (hs.mdifferentiable (by simp)),h₀] at hv
  exact hv

/-- Hypothesis (E) under an isometry. -/
def exhaustion_pull {C : ℝ} (L : Exhaustion hh C) : Exhaustion hg C where
  K R := e ⁻¹' L.K R
  χ R := L.χ R ∘ e
  compact R hR := e.toHomeomorph.isCompact_preimage.mpr (L.compact R hR)
  nested R S hR hS := preimage_mono (L.nested R S hR hS)
  cover := by
    rw [← preimage_iUnion₂,L.cover,preimage_univ]
  smooth R hR := ⟨(L.smooth R hR).1.comp e.contMDiff,
    (L.smooth R hR).2.comp_homeomorph e.toHomeomorph⟩
  range R hR p := L.range R hR (e p)
  one R hR p hp := L.one R hR (e p) hp
  sup R hR := by
    rw [differential_norm e hg hh he ((L.smooth R hR).1.mdifferentiable (by simp))]
    exact L.sup R hR
  three R hR := by
    rw [differential_norm e hg hh he ((L.smooth R hR).1.mdifferentiable (by simp))]
    exact L.three R hR
  support R hR := by
    have hs : {p | mvfderiv I (L.χ R ∘ e) p ≠ 0} ⊆ e ⁻¹' {q | mvfderiv I (L.χ R) q ≠ 0} := by
      intro p hp hq
      refine hp (ContinuousLinearMap.ext fun u => ?_)
      have hd : mvfderiv I (L.χ R ∘ e) p u = mvfderiv I (L.χ R) (e p) (mfderiv I I e p u) :=
        mfderiv_comp_apply p ((L.smooth R hR).1.mdifferentiable (by simp) (e p))
          (e.mdifferentiable (by simp) p) u
      rw [hd,hq]
      rfl
    refine (closure_minimal (hs.trans (preimage_mono subset_closure))
      (isClosed_closure.preimage e.continuous)).trans ?_
    exact preimage_mono (L.support R hR)

omit [T2Space M] [T2Space N] in
theorem exhausted_pull {C : ℝ} (hC : IsExhausted hh C) : IsExhausted hg C :=
  hC.map (exhaustion_pull e hg hh he)

end Curvature.Terminal.BufferWindow
