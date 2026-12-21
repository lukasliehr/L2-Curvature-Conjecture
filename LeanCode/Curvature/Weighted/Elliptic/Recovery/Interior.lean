import Curvature.Weighted.Elliptic.Recovery.Cutoff
import Curvature.Weighted.Elliptic.Recovery.Derivative
import Curvature.Weighted.Elliptic.Recovery.Source

/-!
# The scalar interior estimate on the chosen plateau

For `sc:weighted-elliptic:local-recovery`, apply the quantitative
interior theorem to the same global weak Hessian. The divergence
coefficient is tested only on the chosen compact neighbourhood.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix Matrix.Norms.Frobenius
open scoped Real RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Elliptic

open RicciCoordinates (Mat density)
open Sobolev (classicalGradient)

namespace Recovery
open Metric (cthickening self_subset_cthickening)
open Curvature.Elliptic.DifferenceQuotient (Bounds LocalHessian constant plateau plateau_subset)
open Geometric (WeakSolution forcing)

variable {U V : Region} {K : Set X} {g : X → Mat 3} {Z f u : X → ℝ} {Λ M₁ M₀ : ℝ}
variable {r : ℝ} (c : Cutoff K r)

def derivativeCost (Λ M₁ : ℝ) := 3 * Λ^4 * M₁

theorem Cutoff.coefficients (hr : 0 < r) (hs : cthickening (r/2) K ⊆ U)
    (hΛ : 1 ≤ Λ) (h₁ : 0 ≤ M₁) (hg : Geometric.Metric U g)
    (hc : Buffer.Comparable g (cthickening (r/2) K) Λ)
    (hd : ∀ x ∈ cthickening (r/2) K, ‖classicalGradient g x‖ ≤ M₁) :
    Bounds (Geometric.principal g) c.η (tsupport c.η) (Λ^3)⁻¹ (Λ^3) (derivativeCost Λ M₁) c.M := by
  have hp := one_pos.trans_le hΛ
  have ht := (self_subset_cthickening _).trans (c.expanded hr)
  exact ⟨by positivity,order (one_le_pow₀ hΛ),by unfold derivativeCost; positivity,c.nonneg,
    fun x hx => (hg.symm (hs (ht hx))).inv.smul _,
    fun x hx => elliptic hg (hs (ht hx)) hΛ (hc x (ht hx)),
    fun x hx => derivative_bound hg (hs (ht hx)) hΛ (hc x (ht hx)) (hd x (ht hx)),
    Subset.rfl,fun x _ => c.range x,c.bound⟩

private theorem extended {X Y Z : ℝ≥0∞} {A B : ℝ} (hx : X < ⊤)
    (hb : 0 ≤ B) (h : X.toReal ≤ A * (Y.toReal + B * Z.toReal)) :
    X ≤ ENNReal.ofReal A * (Y + ENNReal.ofReal B * Z) := by
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_toReal hx.ne,ENNReal.ofReal_mul' (by positivity),
    ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),ENNReal.ofReal_mul hb] at he
  exact he.trans (mul_le_mul_right (add_le_add ENNReal.ofReal_toReal_le
    (mul_le_mul_right ENNReal.ofReal_toReal_le _)) _)

theorem Cutoff.interior (hr : 0 < r) (hs : cthickening (r/2) K ⊆ U)
    (hΛ : 1 ≤ Λ) (h₁ : 0 ≤ M₁) (hw : WeakSolution U g Z f u)
    (hz : ContDiffOn ℝ ∞ Z U) (hc : Buffer.Comparable g (cthickening (r/2) K) Λ)
    (hd : ∀ x ∈ cthickening (r/2) K, ‖classicalGradient g x‖ ≤ M₁) :
    eLpNorm (hessian U u) 2 (volume.restrict K) ≤
      ENNReal.ofReal (constant 3 (Λ^3)⁻¹ (Λ^3)) *
        (eLpNorm (forcing g Z f u) 2 (volume.restrict (cthickening (r/2) K)) +
          ENNReal.ofReal (derivativeCost Λ M₁ + c.M) * size U 1 (cthickening (r/2) K) u) := by
  let S := cthickening (r/8) (tsupport c.η)
  have he : S ⊆ cthickening (r/2) K := c.expanded hr
  have hp : (plateau c.η : Set X) ⊆ S :=
    (plateau_subset Subset.rfl).trans (self_subset_cthickening _)
  have hD (x : X) (hx : x ∈ S) :=
    derivative_bound hw.metric (hs (he hx)) hΛ (hc x (he hx)) (hd x (he hx))
  have hu := hw.local_two hz
  have hH : LocalHessian U u (hessian U u) := ⟨hu.hessian_local,hu.weak_hessian⟩
  have hb := c.coefficients hr hs hΛ h₁ hw.metric hc hd
  have hh := hH.estimate c.compact.isCompact (show 0 < r/8 by positivity) (he.trans hs)
    hw.metric.principal_smooth hD c.smooth hb hw.regular.localL2 hw.regular.weak_gradient
    hw.regular.gradient_local (hw.forcing_local hz) hw.divergence
  have hi := hu.hessian_local S (he.trans hs) c.compact.isCompact.cthickening
  have hf := (hi.mono_measure (Measure.restrict_mono hp le_rfl)).2
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono c.cover le_rfl)).trans
    ((extended hf (add_nonneg hb.d_nonneg c.nonneg) hh).trans (mul_le_mul_right ?_ _))
  exact add_le_add (eLpNorm_mono_measure _ (Measure.restrict_mono he le_rfl))
    (mul_le_mul_right ((eLpNorm_mono_measure _ (Measure.restrict_mono he le_rfl)).trans
      (gradient_le _ _ _)) _)

end Recovery
end Curvature.Weighted.Elliptic
