import Curvature.Coulomb.Restart.OrbitDerivatives

/-!
# Regularity of the fixed points on a normal window

Lemma `st:fd043-1:window-implicit`. Let `u(t)` be a fixed point of
`𝓕_t(v) = -R_{g(t)}(Γ(t) + B_{Γ(t)}(v))` on every leaf of a normal window on `[a,b]`, with
`‖u(t)‖ < r` in `X_{g(t)}`, and let `𝓕_t` be `3/8`-Lipschitz on the closed ball of radius `r`. Then
all spatial derivatives of `u` are smooth paths in the coordinate space `X` up to the endpoints.
The continuous representatives are smooth and their gradients are smooth paths in every `Hᵐ`. A
singleton `a = b` is allowed, and no continuity of `u` in time is assumed. Since the norms are
nonnegative, the hypothesis `‖u(t)‖ < r` contains `0 < r`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.WindowData

open Harmonic (X)
open Sobolev (HasWeakPartial axis classicalGradient)
open Connection (Buffer.Path)
open Connection.Buffer (H)
open Weighted (Index)
open Mixed (derivs)
open Window (SobolevPath)
open Shift (SmoothOrbit)

variable {a b C_S K C_A : ℝ} (D : WindowData a b C_S K C_A) {u : ℝ → SkewX} {r : ℝ}

/-- A family of fixed points of `𝓕_t` of size below `r` on a window on which `𝓕_t` is
`3/8`-Lipschitz on the closed ball of radius `r`. -/
structure IsFixedFamily (u : ℝ → SkewX) (r : ℝ) : Prop where
  fixed : ∀ t (ht : t ∈ Icc a b), u t = -((D.regularLeaf ht).inverse Skew₃
    (D.connectionClass t + skewRemainder (D.connectionClass t) (u t)))
  size_lt : ∀ t (ht : t ∈ Icc a b), ((D.leaf ht).normX Skew₃).size (u t) < r
  lipschitz : ∀ t (ht : t ∈ Icc a b) (v w : SkewX), ((D.leaf ht).normX Skew₃).size v ≤ r →
    ((D.leaf ht).normX Skew₃).size w ≤ r → ((D.leaf ht).normX Skew₃).size
      (-((D.regularLeaf ht).inverse Skew₃
          (D.connectionClass t + skewRemainder (D.connectionClass t) v)) -
        -((D.regularLeaf ht).inverse Skew₃
          (D.connectionClass t + skewRemainder (D.connectionClass t) w))) ≤
      3 / 8 * ((D.leaf ht).normX Skew₃).size (v - w)

variable {D}

theorem IsFixedFamily.orbit (h : D.IsFixedFamily u r) : SmoothOrbit a b u :=
  D.orbit_smooth h.fixed h.size_lt h.lipschitz

/-- Lemma `st:fd043-1:window-implicit`. -/
theorem window_implicit (h : D.IsFixedFamily u r) :
    Buffer.Path a b ⊤ u ∧
    (∀ α : Index, ∃ w : ℝ → SkewX, Buffer.Path a b ⊤ w ∧ ∀ t ∈ Icc a b,
      (w t).representative = derivs axis α (u t).representative ∧
        HasWeakPartial ⊤ α (u t).value (w t).value) ∧
    (∀ t ∈ Icc a b, ContDiff ℝ ∞ (u t).representative ∧
      (u t).representative =ᵐ[volume] (u t).value ∧
      ∀ m, ∃ G : H m (Elliptic.Form Skew₃),
        H.value m G =ᵐ[volume] classicalGradient (u t).representative) ∧
    ∀ m, SobolevPath a b ⊤ m fun t => classicalGradient (u t).representative := by
  have ho := h.orbit
  have hG (m : ℕ) := ho.gradient D.le m
  refine ⟨ho.path, fun α => ?_, fun t ht => ⟨ho.representative ht, (u t).representative_ae,
    fun m => ?_⟩, hG⟩
  · obtain ⟨w, hw, he⟩ := ho.derivative α
    refine ⟨w, hw.path, fun t ht => ⟨he t ht, ?_⟩⟩
    have h₁ : ContDiffOn ℝ (Weighted.degree α) (u t).representative (⊤ : Weighted.Region) :=
      ((ho.representative ht).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).contDiffOn
    have h₂ := (Sobolev.classical_weak h₁ α le_rfl).1
    rw [← Mixed.derivs_axis, ← he t ht] at h₂
    exact h₂.congr (ae_restrict_of_ae (u t).representative_ae)
      (ae_restrict_of_ae (w t).representative_ae)
  · obtain ⟨F, -, hF⟩ := hG m
    exact ⟨F t, hF t ht⟩

end Curvature.Coulomb.WindowData
