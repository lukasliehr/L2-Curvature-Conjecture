import Curvature.Strategy.Restrict.Tests

/-!
# Weak derivatives and traces on the restriction

For `st:strategyoftheproof:setting`. A weak derivative on an open prefix of the slab
restricts to a weak derivative on the same prefix of the cut, and the one-sided traces at
the initial leaf are unchanged in the identified labels.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy.Slab

local notation "S₃" => 𝓘(ℝ,Harmonic.X)
local notation "A₄" => 𝓡∂ 4

universe u
variable {S : Slab.{u}} {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ)

theorem inc_measurable : MeasurableEmbedding (S.inc h₀ hs) :=
  (S.inc_embedding h₀ hs).measurableEmbedding

/-- Local integrability on the open prefixes restricts. -/
theorem integrable_inc {r : ℝ} {F : S.M → ℝ} (hF : LocallyIntegrableOn F (S.inner r) S.dM) :
    LocallyIntegrableOn (F ∘ S.inc h₀ hs) ((S.restrict h₀ hs).inner r) (S.restrict h₀ hs).dM := by
  intro p hp
  obtain ⟨U,hU,hi⟩ := hF (S.inc h₀ hs p) hp
  refine ⟨S.inc h₀ hs ⁻¹' U,?_,?_⟩
  · exact ((S.inc_embedding h₀ hs).continuous.continuousWithinAt.tendsto_nhdsWithin
      fun _ hq => hq) hU
  · rw [(S.inc_volume h₀ hs).integrableOn_comp_preimage (S.inc_measurable h₀ hs)]
    exact hi.mono_measure Measure.restrict_le_self

/-- Integrals of functions supported in a retained prefix. -/
theorem integral_support {r : ℝ} (hr : r ≤ s) {F v : S.M → ℝ} (hv : tsupport v ⊆ S.inner r) :
    ∫ p, F (S.inc h₀ hs p) * v (S.inc h₀ hs p) ∂(S.restrict h₀ hs).dM =
      ∫ p, F p * v p ∂S.dM := by
  rw [(S.inc_volume h₀ hs).integral_comp (S.inc_measurable h₀ hs) fun p => F p * v p]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
  rw [image_eq_zero_of_notMem_tsupport fun h => hp
    ⟨(hv h).1.le,((hv h).2.trans_le hr).le⟩,mul_zero]

/-- Weak derivatives restrict. -/
theorem Represents.restrict {r : ℝ} (hr : r ≤ s) {w : List (Fin 4)} {B F : S.M → ℝ}
    (hF : S.Represents r w B F) :
    (S.restrict h₀ hs).Represents r w (B ∘ S.inc h₀ hs) (F ∘ S.inc h₀ hs) := by
  refine ⟨integrable_inc h₀ hs hF.source,integrable_inc h₀ hs hF.target,fun v hv => ?_⟩
  have hv' := hv.extend h₀ hs hr
  have he : S.extend h₀ hs v ∘ S.inc h₀ hs = v := funext (S.extend_inc h₀ hs v)
  have hw := S.restrict_word h₀ hs w hv'.smooth
  rw [he] at hw
  have h := hF.equation _ hv'
  rw [← integral_support h₀ hs hr hv'.support,
    ← integral_support h₀ hs hr (hv'.word w).support] at h
  rw [hw]
  exact (integral_congr_ae (Eventually.of_forall fun p => by
    simp only [Function.comp_apply,S.extend_inc h₀ hs])).symm.trans h

/-- Traces at the initial leaf restrict. -/
theorem Trace.restrict {r : ℝ} (hr : r ≤ s) {F : S.M → ℝ} {F₀ : S.Leaf S.zero → ℝ}
    (hF : S.Trace (Ioo 0 r) 0 F F₀) :
    (S.restrict h₀ hs).Trace (Ioo 0 r) 0 (F ∘ S.inc h₀ hs) (F₀ ∘ S.label h₀ hs) := by
  have he : MeasurableEmbedding (S.label h₀ hs) :=
    (S.label h₀ hs).toHomeomorph.measurableEmbedding
  have hi (f v : S.Leaf S.zero → ℝ) :
      ∫ z, f (S.label h₀ hs z) * v (S.label h₀ hs z)
        ∂(S.restrict h₀ hs).μ (S.restrict h₀ hs).zero = ∫ z, f z * v z ∂S.μ S.zero :=
    (S.label_volume h₀ hs).integral_comp he fun z => f z * v z
  refine ⟨fun z => ?_,fun v hv hc => ?_⟩
  · obtain ⟨U,hU,hi'⟩ := hF.integrable (S.label h₀ hs z)
    exact ⟨_,(S.label h₀ hs).continuous.continuousAt hU,
      ((S.label_volume h₀ hs).integrableOn_comp_preimage he).mpr hi'⟩
  · let v' : S.Leaf S.zero → ℝ := v ∘ (S.label h₀ hs).symm
    have hv' : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ v' := hv.comp (S.label h₀ hs).symm.contMDiff
    have hc' : HasCompactSupport v' :=
      hc.comp_homeomorph (S.label h₀ hs).symm.toHomeomorph
    have hz (z) : v' (S.label h₀ hs z) = v z :=
      congrArg v ((S.label h₀ hs).symm_apply_apply z)
    have h := hF.limit v' hv' hc'
    rw [← hi F₀ v'] at h
    simp only [hz] at h
    refine h.congr' ?_
    have hm : ∀ᶠ u in 𝓝[Ioo 0 r] (0:ℝ) ⊓ ae volume, u ∈ Ioo 0 r :=
      mem_inf_of_left self_mem_nhdsWithin
    filter_upwards [hm] with u hu
    rw [← hi (fun z => F (S.X (u,z))) v']
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hz,Function.comp_apply,S.inc_X h₀ hs ⟨hu.1.le,(hu.2.trans_le hr).le⟩]

end Curvature.Strategy.Slab
