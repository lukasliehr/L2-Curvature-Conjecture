import Curvature.Initial.GlobalGram.Extension
import Curvature.Initial.GlobalGram.Realization

/-!
# Dyadic Gram estimate including the ball at zero

Theorem `st:scalar-assembly:global-Gram-thm`. The hypotheses use
the integral representatives of the signed scalar operator.
Membership in L² follows from (P6), so the real norms in the
local comparison are finite. The separated test is conditional
on J being positive. The extension is unique among all bounded
complex-linear maps agreeing almost everywhere on the given core.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace Topology
noncomputable section

namespace Curvature.Initial.GlobalGram
open FIO (Scalar)
open ScalarAssembly (Phase P6 pair band BallSupport)
open Bounds (D Bounded)
open Parabolic.Graph (Field)
open Inversion (Seed Sign Amplitude)

variable {g : Field} {u : Seed} {R₀ R z ρ : ℝ} {a : Phase g u R₀}
    {σ : Sign} {b : Amplitude} {hb : Bounded b}

def Agrees (a : Phase g u R₀) (σ : Sign) (hb : Bounded b) (U : Operator) :=
  ∀ v : D, ⇑(U v.val) =ᵐ[volume] a.T σ hb v

def Conclusion (a : Phase g u R₀) (σ : Sign) (hb : Bounded b) (J : ℕ) (z ρ R : ℝ) :=
  ∃ U : Operator, Agrees a σ hb U ∧
    (∀ S : Operator, Agrees a σ hb S → S = U) ∧ Estimates J z ρ R U

theorem global_gram (h : P6 a σ hb R) (J : ℕ) (hz : 0 ≤ z) (hρ : 0 ≤ ρ)
    (bands : ∀ {Λ : ℝ}, 1 ≤ Λ → ∀ {v : D}, v ∈ band Λ 2 →
      |lpNorm (a.T σ hb v) 2 volume ^ 2 - z * ‖v.val‖^2| ≤ ρ * ‖v.val‖^2)
    (ball : ∀ {v : D}, BallSupport v 2 →
      |lpNorm (a.T σ hb v) 2 volume ^ 2 - z * ‖v.val‖^2| ≤ ρ * ‖v.val‖^2)
    (sep : 1 ≤ J → ∀ {Λ : ℝ}, 1 ≤ Λ → ∀ {v w : D},
      (∀ᵐ ξ ∂volume, ‖ξ‖ ∉ Icc Λ (2*Λ) → v.val ξ = 0) → BallSupport w (Λ/2) →
      ‖pair (a.T σ hb v) (a.T σ hb w)‖ ≤ ρ * ‖v.val‖ * ‖w.val‖) :
    Conclusion a σ hb J z ρ R := by
  have H : Comparison (realize h) J z ρ R := by
    refine ⟨hz,hρ,h.nonneg,?_,?_,realize_long h⟩
    · intro v hv
      rw [realize_norm]
      rcases hv with hf|⟨Λ,hΛ,hf⟩
      · exact ball hf
      exact bands hΛ hf
    · intro hJ Λ hΛ v w hv hw
      rw [realize_pair]
      exact sep hJ hΛ hv hw
  obtain ⟨U,hu,hU,he⟩ := H.extension
  exact ⟨U,fun v => by rw [hu]; exact realize_ae h v,fun S hS =>
    hU S fun v => Lp.ext ((hS v).trans (realize_ae h v).symm),he⟩

/-- All L² classes supported in the ball automatically give inputs
in D, with precisely the given representative class. -/
theorem global_gram_ball (h : P6 a σ hb R) (J : ℕ) (hz : 0 ≤ z) (hρ : 0 ≤ ρ)
    (bands : ∀ {Λ : ℝ}, 1 ≤ Λ → ∀ {v : D}, v ∈ band Λ 2 →
      |lpNorm (a.T σ hb v) 2 volume ^ 2 - z * ‖v.val‖^2| ≤ ρ * ‖v.val‖^2)
    (ball : ∀ v : Scalar, ∀ hv : ∀ᵐ ξ ∂volume, 2 < ‖ξ‖ → v ξ = 0,
      |lpNorm (a.T σ hb ⟨v,2,by norm_num,hv⟩) 2 volume ^ 2 - z * ‖v‖^2| ≤ ρ * ‖v‖^2)
    (sep : 1 ≤ J → ∀ {Λ : ℝ}, 1 ≤ Λ → ∀ {v w : D},
      (∀ᵐ ξ ∂volume, ‖ξ‖ ∉ Icc Λ (2*Λ) → v.val ξ = 0) → BallSupport w (Λ/2) →
      ‖pair (a.T σ hb v) (a.T σ hb w)‖ ≤ ρ * ‖v.val‖ * ‖w.val‖) :
    Conclusion a σ hb J z ρ R :=
  global_gram h J hz hρ bands (fun {v} hv => ball v.val hv) sep

end Curvature.Initial.GlobalGram
