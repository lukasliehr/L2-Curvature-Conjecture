import Curvature.Initial.ForcedStrip.Norms.Basic

/-!
# Horizontal classes and their distributional sizes

For item (S4) of `st:initial-angular:setting`, a scalar field
outside the indicated order has infinite size. The order-zero
identity includes this case. All order changes preserve the
test action and the Bessel multiplier is an isometry.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap
noncomputable section

namespace Curvature.Initial.ForcedStrip.Norms
open Parabolic.Graph (Plane)
open Sobolev (Hs weight)
open Sobolev.VectorDistribution (complexInjection complexInjection_injective
  complexInjection_physical complexInjection_apply L1Loc Test schwartz)

variable {ρ σ : ℝ} {f : Plane → ℂ} {u v : Horizontal ρ}

theorem Represents.unique (hu : Represents f u) (hv : Represents f v) : u = v := by
  obtain ⟨_,hu⟩ := hu
  obtain ⟨_,hv⟩ := hv
  exact complexInjection_injective ρ (hu.trans hv.symm)

theorem Represents.size_eq (hu : Represents f u) : size ρ f = ‖u‖ₑ := by
  have he : ∃ v : Horizontal ρ, Represents f v := ⟨u,hu⟩
  rw [size,dif_pos he,he.choose_spec.unique hu]

theorem finite_iff : size ρ f ≠ ⊤ ↔ ∃ v : Horizontal ρ, Represents f v := by
  constructor
  · intro hn
    by_contra he
    exact hn (dif_neg he)
  · rintro ⟨v,hv⟩
    rw [hv.size_eq]
    exact enorm_ne_top

theorem Represents.lower (hu : Represents f u) (hs : σ ≤ ρ) :
    Represents f (Hs.lower hs u) := by
  obtain ⟨hf,he⟩ := hu
  refine ⟨hf,Eq.trans ?_ he⟩
  apply Subtype.ext
  funext φ
  rw [complexInjection_apply,complexInjection_apply,Hs.action_lower]

theorem lower_le (hs : σ ≤ ρ) (f : Plane → ℂ) : size σ f ≤ size ρ f := by
  by_cases hn : size ρ f = ⊤
  · rw [hn]; exact le_top
  obtain ⟨v,hv⟩ := finite_iff.mp hn
  rw [(hv.lower hs).size_eq,hv.size_eq]
  exact enorm_le_iff_norm_le.mpr (Hs.norm_lower_le hs v)

theorem Represents.action (hu : Represents f u) (φ : Test 2 ℂ) :
    Hs.action ρ u (schwartz φ) = ∫ y, φ y * f y := by
  obtain ⟨hf,he⟩ := hu
  rw [← complexInjection_apply,he,L1Loc.injection_ofFunction]
  rfl

theorem physical {u : Horizontal 0} (hu : Represents f u) :
    ⇑(Hs.zeroEquiv 2 ℂ u) =ᵐ[volume] f := by
  obtain ⟨hf,he⟩ := hu
  rw [complexInjection_physical le_rfl] at he
  have hh := L1Loc.injection_injective he
  have ht := L1Loc.repr_ofFunction ℂ
    ((Lp.memLp (Hs.physical le_rfl u)).locallyIntegrable (by norm_num : (1:ℝ≥0∞) ≤ 2))
  rw [hh] at ht
  rw [← Hs.physical_zero]
  exact ht.symm.trans (L1Loc.repr_ofFunction ℂ hf)

theorem represents_L2 (hf : MemLp f 2 volume) :
    Represents f ((Hs.zeroEquiv 2 ℂ).symm (hf.toLp f)) := by
  refine ⟨hf.locallyIntegrable (by norm_num),?_⟩
  apply Subtype.ext
  funext φ
  rw [complexInjection_apply,Hs.action_zero,LinearIsometryEquiv.apply_symm_apply,
    L1Loc.injection_ofFunction]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun y hy => congrArg (φ y * ·) hy)

theorem size_zero (hf : AEStronglyMeasurable f volume) :
    size 0 f = eLpNorm f 2 volume := by
  by_cases hm : MemLp f 2 volume
  · rw [(represents_L2 hm).size_eq,← ofReal_norm,LinearIsometryEquiv.norm_map,ofReal_norm,
      Lp.enorm_def,eLpNorm_congr_ae hm.coeFn_toLp]
  have h₁ : eLpNorm f 2 volume = ⊤ := by
    by_contra h
    exact hm ⟨hf,lt_top_iff_ne_top.mpr h⟩
  rw [h₁]
  by_contra hn
  obtain ⟨u,hu⟩ := finite_iff.mp hn
  apply (not_lt_of_ge h₁.ge)
  rw [← eLpNorm_congr_ae (physical hu)]
  exact (Lp.memLp _).2

def bessel (ρ β : ℝ) : Horizontal ρ ≃ₗᵢ[ℂ] Horizontal (ρ-β) :=
  (Hs.store ρ 2 ℂ).trans (Hs.store (ρ-β) 2 ℂ).symm

theorem bessel_frequency (β : ℝ) (u : Horizontal ρ) (ξ : Plane) :
    (bessel ρ β u).frequency ξ = weight ξ ^ β • u.frequency ξ := by
  change weight ξ ^ (-(ρ-β)) • u.stored ξ = weight ξ ^ β • weight ξ ^ (-ρ) • u.stored ξ
  rw [← mul_smul,← Real.rpow_add (Sobolev.weight_pos ξ)]
  congr 2
  ring

theorem tests_dense (ρ : ℝ) :
    Dense ((Hs.ofSchwartz ρ) '' {φ : 𝓢(Plane,ℂ) | HasCompactSupport φ}) :=
  Hs.dense_compact_physical ρ 2

end Curvature.Initial.ForcedStrip.Norms
