import Curvature.Optical.Buffer.Prepared
import Curvature.Strategy.Provisional.AngularCharts

/-!
# The normalized optical charts on a transported slab

For `st:fd147-3:buffer`, field (1) of the prepared buffer. The angular charts at the size `r` give
the bounds `√(1+110r)` and `(1-110r)^{-1/2}` of the chart `(-u,-d_ωu)` of the increasing phase
`u = -v_σ` and of its inverse, the sum `128r` for the null lapse, its angular derivative and the
Gram form, and the upper chord factor `1+128r`.
-/

open Module Set Manifold
open scoped ContDiff Manifold RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Aggregation.PrefixAngular

open Angular (Space Sphere planeAt)
open Dispersive (angularD)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.Buffer (BufferSlab)
open Optical.NormalData (Event Seed Sign plus Ψ)
open Optical.NormalizedPhase (scaled)
open Strategy.Provisional

variable {S Λ r : ℝ} {T : TransportedDatum S}

/-- The signed phase as a family is the negative of the increasing phase. -/
theorem scaled_neg (h : UniformDatum T Λ) (σ : Sign) : scaled σ (T.u σ) = (h.buffer σ).neg :=
  funext fun q => (UniformDatum.scaled_eq σ (q.1,q.2.1) q.2.2).trans
    (congrFun (h.buffer_neg σ) q).symm

/-- Field (1) of a prepared buffer from the angular charts of the prefix. -/
theorem normalized (h : UniformDatum T Λ) {a : Seed} (H : AngularEstimates h a r) (σ : Sign) :
    (h.buffer σ).Normalized r := by
  have hC := H.full.charts σ
  have hl (p : Event) (v : Space) : h.product.length p v = (h.buffer σ).slab.length p v :=
    congrFun ((h.buffer plus).product_length p) v
  have hs (t : ℝ) (ht : t ∈ Icc 0 S) (θ : Sphere) : ∃ e : Space ≃ₘ[ℝ] PhaseSpace θ,
      (⇑e = fun x => -Ψ (h.buffer σ).u t θ x) ∧
      (∀ x v, ‖fderiv ℝ e x v‖ ≤ √(1 + 110 * r) * (h.buffer σ).slab.length (t,x) v) ∧
      ∀ y Y, (h.buffer σ).slab.length (t,e.symm y) (fderiv ℝ e.symm y Y) ≤
        (√(1 - 110 * r))⁻¹ * ‖Y‖ := by
    obtain ⟨e,he,h₁,h₂,-⟩ := hC.slices θ t ht
    refine ⟨e,?_,fun x v => ?_,fun y Y => ?_⟩
    · rw [he,scaled_neg h]
      exact funext fun x => (h.buffer σ).optical_neg θ t x
    · rw [← hl]
      exact h₁ x v
    · rw [← hl]
      exact h₂ y Y
  constructor
  · intro t ht θ
    obtain ⟨e,he,-⟩ := hs t ht θ
    exact ⟨e,congrFun he⟩
  · intro t ht θ x v
    obtain ⟨e,he,h₁,-⟩ := hs t ht θ
    rw [← he]
    exact h₁ x v
  · intro t ht θ x v
    obtain ⟨e,he,-,h₂⟩ := hs t ht θ
    rw [← he]
    have hd : fderiv ℝ e.symm (e x) (fderiv ℝ e x v) = v := by
      have h₃ := (e.symm.contDiff.differentiable (by simp) (e x)).hasFDerivAt.comp x
        (e.contDiff.differentiable (by simp) x).hasFDerivAt
      have h₄ : (e.symm ∘ e) = id := funext e.symm_apply_apply
      rw [h₄] at h₃
      exact DFunLike.congr_fun (h₃.unique (hasFDerivAt_id x)) v
    have h₅ := h₂ (e x) (fderiv ℝ e x v)
    rwa [hd,e.symm_apply_apply] at h₅
  · intro t ht x θ
    have hN : (h.buffer σ).N (t,x) = T.V σ (t,x) :=
      funext fun ν => congrArg Prod.snd (T.phase_N (σ := σ) (θ := ν) (p := (t,x)) ht)
    have hb : (h.buffer σ).b (t,x) = T.b σ (t,x) :=
      funext fun ν => T.phase_b (σ := σ) (θ := ν) (p := (t,x)) ht
    have h₁ := H.pointwise σ (t,x) ht θ
    have hG : (h.buffer σ).G (t,x) θ = angularGram T σ (t,x) θ := by
      rw [BufferSlab.G,BufferSlab.dN,hN]
      rfl
    rw [BufferSlab.gramDefect,hG,BufferSlab.db,hb]
    exact h₁
  · intro t ht x θ ν
    have h₁ := (hC.chords (t,x) ⟨ht,mem_univ _⟩ θ ν).2
    rw [hl,h.product_V (p := (t,x)) ht,h.product_V (p := (t,x)) ht] at h₁
    have hN (ν : Sphere) : (h.buffer σ).N (t,x) ν = T.V σ (t,x) ν :=
      congrArg Prod.snd (T.phase_N (σ := σ) (θ := ν) (p := (t,x)) ht)
    rw [hN,hN]
    exact h₁

end Curvature.Aggregation.PrefixAngular
