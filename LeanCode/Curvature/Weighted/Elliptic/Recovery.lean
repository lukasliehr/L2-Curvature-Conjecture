import Curvature.Weighted.Elliptic.Recovery.Interior

/-!
# Scalar local H² recovery

Part 3, Lemma 16.13 (`sc:weighted-elliptic:local-recovery`).
`Geometric.WeakSolution.local_two` gives the qualitative conclusion.
Here the constant is selected using only the compact set, clearance
and numerical bounds. The ambient chart for the ordered weak
derivatives may be larger than the one used to compute the buffer.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix Matrix.Norms.Frobenius
open scoped Real RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Elliptic

open RicciCoordinates (Mat density)
open Sobolev (classicalGradient)

namespace Recovery

open Metric (cthickening)
open Curvature.Elliptic.DifferenceQuotient (constant)
open Geometric (WeakSolution)

variable {U V : Region} {K : Set X} {g : X → Mat 3} {Z f u : X → ℝ} {Λ M₁ M₀ : ℝ}
variable {r : ℝ}

def Cutoff.cost (c : Cutoff K r) (Λ M₁ M₀ : ℝ) :=
  1 + ENNReal.ofReal (constant 3 (Λ^3)⁻¹ (Λ^3)) *
    (ENNReal.ofReal (Λ^2) * (ENNReal.ofReal M₀ + 1) + ENNReal.ofReal (derivativeCost Λ M₁ + c.M))

theorem Cutoff.cost_finite (c : Cutoff K r) (Λ M₁ M₀ : ℝ) : c.cost Λ M₁ M₀ < ⊤ := by
  unfold cost
  finiteness

private theorem combine (A B D M X Y : ℝ≥0∞) :
    Y + A * (B * (M * Y + X) + D * Y) ≤ (1 + A * (B * (M + 1) + D)) * (X + Y) := by
  rw [add_mul,one_mul,mul_assoc A,add_mul (B * (M+1)),mul_assoc B,add_mul M,one_mul]
  exact add_le_add le_add_self (mul_le_mul_right (add_le_add
    (mul_le_mul_right (add_le_add (mul_le_mul_right le_add_self _) le_self_add) _)
    (mul_le_mul_right le_add_self _)) _)

theorem Cutoff.estimate (c : Cutoff K r) (hc : IsCompact K) (hr : 0 < r)
    (hs : cthickening (r/2) K ⊆ U) (hΛ : 1 ≤ Λ) (h₁ : 0 ≤ M₁)
    (hw : WeakSolution U g Z f u) (hz : ContDiffOn ℝ ∞ Z U)
    (hg : Buffer.Comparable g (cthickening (r/2) K) Λ)
    (hd : ∀ x ∈ cthickening (r/2) K, ‖classicalGradient g x‖ ≤ M₁)
    (hZ : ∀ x ∈ cthickening (r/2) K, |Z x| ≤ M₀) :
    size U 2 K u ≤ c.cost Λ M₁ M₀ * (eLpNorm f 2 (volume.restrict (cthickening (r/2) K)) +
      size U 1 (cthickening (r/2) K) u) := by
  have hh := c.interior hr hs hΛ h₁ hw hz hg hd
  have hf := forcing_bound hw hz hs hc.cthickening hΛ hg hZ
  exact (size_le U K u).trans ((add_le_add (size_mono U 1 (Metric.self_subset_cthickening K) u)
    (hh.trans (mul_le_mul_right (add_le_add hf le_rfl) _))).trans (combine _ _ _ _ _ _))

theorem uniform (hc : IsCompact K) (hr : 0 < r) (hΛ : 1 ≤ Λ) (h₁ : 0 ≤ M₁) (_h₀ : 0 ≤ M₀) :
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C < ⊤ ∧ ∀ {U : Region}, cthickening (r/2) K ⊆ U →
      ∀ {g : X → Mat 3} {Z f u : X → ℝ},
        WeakSolution U g Z f u → ContDiffOn ℝ ∞ Z U →
        Buffer.Comparable g (cthickening (r/2) K) Λ →
        (∀ x ∈ cthickening (r/2) K, ‖classicalGradient g x‖ ≤ M₁) →
        (∀ x ∈ cthickening (r/2) K, |Z x| ≤ M₀) →
        size U 2 K u ≤ C * (eLpNorm f 2 (volume.restrict (cthickening (r/2) K)) +
          size U 1 (cthickening (r/2) K) u) := by
  obtain ⟨c⟩ := cutoff hc hr
  exact ⟨c.cost Λ M₁ M₀,le_self_add,c.cost_finite _ _ _,
    fun {_} hs {_ _ _ _} => c.estimate hc hr hs hΛ h₁⟩

theorem estimate (hc : IsCompact K) (hn : K.Nonempty) (hs : K ⊆ V)
    (hΛ : 1 ≤ Λ) (h₁ : 0 ≤ M₁) (h₀ : 0 ≤ M₀) :
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C < ⊤ ∧ ∀ {U : Region}, V ≤ U →
      ∀ {g : X → Mat 3} {Z f u : X → ℝ},
        WeakSolution U g Z f u → ContDiffOn ℝ ∞ Z U →
        Buffer.Comparable g (Buffer.plus V K) Λ →
        (∀ x ∈ Buffer.plus V K, ‖classicalGradient g x‖ ≤ M₁) →
        (∀ x ∈ Buffer.plus V K, |Z x| ≤ M₀) →
        size U 2 K u ≤ C *
          (eLpNorm f 2 (volume.restrict (Buffer.plus V K)) + size U 1 (Buffer.plus V K) u) := by
  obtain ⟨C,hC,hf,he⟩ := uniform hc (Buffer.radius_pos hc hn hs) hΛ h₁ h₀
  exact ⟨C,hC,hf,fun {_} h {_ _ _ _} => he ((Buffer.inside hc hn hs).trans h)⟩

end Recovery
end Curvature.Weighted.Elliptic
