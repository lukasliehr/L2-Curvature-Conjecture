import Curvature.Coulomb.Buffer.Growth

/-!
# Fermi transport on a classical buffer

Lemma `st:coulomb:classical-buffer:estimate`. An orthonormal frame of the first leaf has exactly one
Fermi transport. The frame and its connection are smooth paths in all coordinate spaces, and the
norm `N = ‖Γ‖₂ + ‖∇Γ‖₂` on the leaves satisfies an affine integral inequality, hence grows at most
exponentially. The singleton `s = b` is included and has no Fermi equation.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Buffer

open BufferData
open Harmonic (X)
open Optical.NormalData (Event)
open Sobolev (classicalGradient Gradient)
open Window (BoundedPath SobolevPath)

local notation "I" => 𝓘(ℝ, X)

variable {s b c l C_S H : ℝ}

theorem transportCost_nonneg (hC : 1 ≤ C_S) (hH : 0 ≤ H) : 0 ≤ transportCost C_S H := by
  have := zero_le_one.trans hC
  unfold transportCost
  positivity

/-- **Lemma `st:coulomb:classical-buffer:estimate`.** For buffer data on `[s,b]` with bounds
`(c,λ,C_S,H)` and a smooth orthonormal frame `E₀` of the leaf at s with bounded coefficients and
`D_x E₀ ∈ Hʳ` for all r there is exactly one smooth spatial frame E with `E(s) = E₀` that satisfies
the Fermi equation if `s < b`. It is orthonormal on every leaf. The coefficients are in
`C^∞(J;C_b^r)`, and `D_x E` and the components of `Γ_{ab}(X) = g(∇_X E_b,E_a)` are in `C^∞(J;Hʳ)`
for all r. The continuous function `N(t) = ‖Γ(t)‖₂ + ‖∇Γ(t)‖₂` satisfies the integral inequality
with `C = 20(1+C_S)(1+H)³` and the exponential bound. -/
theorem fermi_transport (B : BufferData s b c l C_S H) {E₀ : Fin 3 → X → X}
    (h₀ : Frame (Leaf.metric B.space (B.time (left_mem_Icc.mpr B.le))) E₀)
    (hb : ∃ C, ∀ x, ‖frameArray fun i => E₀ i x‖ ≤ C)
    (hD : ∀ r, ∃ u : Connection.Buffer.H r (Gradient 3 Mat₃), Connection.Buffer.H.value r u
      =ᵐ[volume] classicalGradient fun x => frameArray fun i => E₀ i x) :
    ∃ E : Fin 3 → Event → X, (IsFermi B E₀ E ∧
        ∀ E', IsFermi B E₀ E' → ∀ i, ∀ t ∈ Icc s b, ∀ x, E' i (t,x) = E i (t,x)) ∧
      (∀ t (ht : t ∈ Icc s b), Frame (Leaf.metric B.space (B.time ht)) fun i x => E i (t,x)) ∧
      (∀ r, (BoundedPath s b ⊤ r fun t x => frameArray fun i => E i (t,x)) ∧
        (SobolevPath s b ⊤ r fun t => classicalGradient fun x => frameArray fun i => E i (t,x)) ∧
        SobolevPath s b ⊤ r fun t => slotArray (Leaf.rotation B.space E t)) ∧
      (∀ t (ht : t ∈ Icc s b),
        let hg := Leaf.riemannian B.space (B.time ht)
        let Γ := Leaf.rotation B.space E t
        Γ = rotational hg.toSmoothMetric (fun i x => E i (t,x)) ∧
          IsH1 hg Γ (cov hg.toSmoothMetric Γ) ∧
          connectionNorm B E t = size hg 2 Γ + size hg 2 (cov hg.toSmoothMetric Γ)) ∧
      ContinuousOn (connectionNorm B E) (Icc s b) ∧
      ∀ t ∈ Icc s b, connectionNorm B E t ≤ connectionNorm B E s +
            transportCost C_S H * ∫ u in s..t, (1 + connectionNorm B E u) ∧
        connectionNorm B E t ≤ (connectionNorm B E s + transportCost C_S H * (t - s)) *
          Real.exp (transportCost C_S H * (t - s)) := by
  obtain ⟨E,hE,hu,hF,hp⟩ := B.fermi_frame h₀ hb hD
  obtain ⟨p,-,hL⟩ := B.connection_bounds hF (fun r => (hp r).1) fun r => (hp r).2
  have hN : ContinuousOn (connectionNorm B E) (Icc s b) ∧ ∀ t ∈ Icc s b, connectionNorm B E t ≤
      connectionNorm B E s + transportCost C_S H * ∫ u in s..t, (1 + connectionNorm B E u) := by
    rcases B.le.eq_or_lt with hs | hs
    · subst hs
      refine ⟨by rw [Icc_self]; exact continuousOn_singleton _ _,fun t ht => ?_⟩
      obtain rfl : t = s := le_antisymm ht.2 ht.1
      rw [intervalIntegral.integral_same,mul_zero,add_zero]
    · exact connection_growth (hE.isFrame h₀ hs) (hE.fermi hs) (fun r => (hp r).1)
        fun r => (hp r).2
  refine ⟨E,⟨hE,hu⟩,hF,fun r => ⟨(hp r).1,(hp r).2,p r⟩,fun t ht => ?_,hN.1,fun t ht =>
    ⟨hN.2 t ht,Window.integral_growth B.le (transportCost_nonneg B.one_le_S B.H_nonneg) hN.1 hN.2 t
      ht⟩⟩
  obtain ⟨h₁,-,-,-,-,h₂,-⟩ := hL t ht
  refine ⟨h₁,h₂,?_⟩
  rw [connectionNorm,dif_pos ht,h₁]
  rfl

end Curvature.Coulomb.Buffer
