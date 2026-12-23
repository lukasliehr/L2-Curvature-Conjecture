import Curvature.Recovery.LapseStep.Geometry
import Curvature.Recovery.LapseStep.Pointwise

/-!
# Finite-order lapse recovery

Lemma `st:classical-lapse:recovery-step`. The coefficients are paths of order `l` in every `C_b^m`
and `H^m`. The energy equation gives the path of `1 - n` in the homogeneous energy space, gradient
continuity gives all orders of `Dn`, and the gradient with two further orders gives the pointwise
norms of `n`. The time order of the conclusion is exactly that of the coefficients.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section

namespace Curvature.Recovery.LapseStep

open Coulomb.Window (BoundedPath SobolevPath)
open Elliptic.WindowEnergy (Energy)
open Sobolev (classicalGradient)
open Terminal (components)
open Weighted (X)

/-- The energy class of `1 - n`, from `1 - n ∈ L⁶` and `Dn ∈ L²`. -/
theorem exists_energy {n : X → ℝ} (hn : ContDiff ℝ ∞ n) (h₆ : MemLp (fun x => 1 - n x) 6 volume)
    (h₂ : MemLp (classicalGradient n) 2 volume) :
    ∃ u : Energy, ⇑u.value =ᵐ[volume] fun x => 1 - n x := by
  have hs : ContDiff ℝ ∞ fun x => 1 - n x := contDiff_const.sub hn
  have hf : ContDiff ℝ 1 fun x => 1 - n x := hs.of_le (by simp)
  have hw : Sobolev.HasWeakGradient ⊤ (fun x => 1 - n x)
      (classicalGradient fun x => 1 - n x) :=
    ⟨hf.continuous.locallyIntegrable.locallyIntegrableOn _, fun _ =>
      Sobolev.hasWeakDeriv_of_contDiffOn hf.contDiffOn _⟩
  obtain ⟨u, hu, -⟩ := Sobolev.Homogeneous.exists_representative ℝ hw h₆
    (h₂.neg.ae_eq (.of_forall fun x => (gradient_one_sub x).symm))
  exact ⟨u, hu⟩

/-- **Lemma** `st:classical-lapse:recovery-step`. The metrics `g(t)`, the tensors `k(t)` and the
lapse `n(t)` are smooth in space on `ℝ³`, `Λ⁻¹ e ≤ g(t) ≤ Λ e`, `Δ_g n = n |k|²_g`, and `1 - n(t)`
is the class `u(t)` of the homogeneous energy space. If the components of `g` are of class `Cˡ` in
time in every `C_b^m` and those of `k` in every `H^m`, then `u` is of class `Cˡ` in the energy
space, `g⁻¹` and `n` are of class `Cˡ` in every `C_b^m`, and `Dn` in every `H^m`. -/
theorem recovery_step {s₀ s₁ Λ : ℝ} {l : ℕ∞} {g k : ℝ → BilinearField 𝓘(ℝ,X) X}
    {n : ℝ → X → ℝ} {u : ℝ → Energy} (hs : s₀ < s₁) (hΛ : 1 ≤ Λ)
    (hg : ∀ t ∈ Icc s₀ s₁, IsRiemannian 𝓘(ℝ,X) (g t))
    (hk : ∀ t ∈ Icc s₀ s₁, ContDiff ℝ ∞ (components (k t)))
    (hn : ∀ t ∈ Icc s₀ s₁, ContDiff ℝ ∞ (n t))
    (hc : ∀ t ∈ Icc s₀ s₁, MetricWeights.Comparable (g t) Λ)
    (he : ∀ t (ht : t ∈ Icc s₀ s₁) (x : X), Harmonic.laplacian (hg t ht) (n t) x =
      n t x * Initial.normSq (hg t ht) (k t) x)
    (hu : ∀ t ∈ Icc s₀ s₁, ⇑(u t).value =ᵐ[volume] fun x => 1 - n t x)
    (hG : ∀ m, BoundedPath s₀ s₁ l m fun t => components (g t))
    (hK : ∀ m, SobolevPath s₀ s₁ l m fun t => components (k t)) :
    Connection.Buffer.Path s₀ s₁ l u ∧ ∀ m,
      BoundedPath s₀ s₁ l m (fun t x => (components (g t) x)⁻¹) ∧ BoundedPath s₀ s₁ l m n ∧
        SobolevPath s₀ s₁ l m fun t => classicalGradient (n t) := by
  have hM := metric_array hΛ hg hc hG
  have hV := potential_path hM hs.le hk hK fun t ht => potential_nonneg (hg t ht)
  have hF : LapseField s₀ s₁ (fun t => components (g t))
      (fun t x => potential (components (g t) x) (components (k t) x)) n u :=
    { smooth := hn
      energy := hu
      equation := fun t ht x => by
        rw [flux_divergence (hg t ht) (hM.flux_field ht) (hn t ht) x (hM.det_pos ht x), he t ht,
          potential_components (hg t ht)]
        ring }
  have hE := hF.energy_path hs hM hV
  have hD := hF.gradient_path hs hM hV
  exact ⟨hE, fun m => ⟨hM.inverse_path hs.le m,
    lapse_bounded hs.le hE hn hu (fun t ht => hF.gradient_ae ht) hD m, hD m⟩⟩

end Curvature.Recovery.LapseStep
