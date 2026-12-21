import Curvature.Calculus.ZeroExtension
import Curvature.Registration.Reference

/-!
# Cutoffs given on the two open domains

For Definition 32.5 a function defined on each open domain may first
be assigned arbitrary values outside it. Extension by zero supplies
the global cutoffs used for the construction of the field.

See `st:registration:reference-setting`.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Scalar (Target)

theorem reference_cutoff {V Q U : Set Target} {χ : Target → ℝ}
    (ho : IsOpen V) (hc : ContDiffOn ℝ ∞ χ V) (hk : HasCompactSupport (V.restrict χ))
    (hQ : IsCompact Q) (hs : ∀ q ∈ tsupport (V.restrict χ), q.val ∈ Q)
    (hu : U ⊆ V) (he : EqOn χ 1 U) :
    ContDiff ℝ ∞ (V.indicator χ) ∧ EqOn (V.indicator χ) 1 U ∧ tsupport (V.indicator χ) ⊆ Q := by
  refine ⟨contMDiff_iff_contDiff.mp (smooth_zero_extension ho hc.contMDiffOn hk).1,
    fun x hx => (indicator_of_mem (hu hx) χ).trans (he hx),?_⟩
  apply closure_minimal _ hQ.isClosed
  intro x hx
  have hv : x ∈ V := by
    by_contra hn
    exact hx (indicator_of_notMem hn χ)
  exact hs ⟨x,hv⟩ (subset_tsupport _ (fun h => hx ((indicator_of_mem hv χ).trans h)))

theorem terminal_cutoff {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace Harmonic.X N]
    {U D : Set N} {κ : N → ℝ} (ho : IsOpen U)
    (hc : ContMDiffOn 𝓘(ℝ,Harmonic.X) 𝓘(ℝ,ℝ) ∞ κ U) (hk : HasCompactSupport (U.restrict κ))
    (hs : D ⊆ U) (he : ∀ᶠ q in 𝓝ˢ D, κ q = 1) :
    ContMDiff 𝓘(ℝ,Harmonic.X) 𝓘(ℝ,ℝ) ∞ (U.indicator κ) ∧
      HasCompactSupport (U.indicator κ) ∧ tsupport (U.indicator κ) ⊆ U ∧
      ∀ᶠ q in 𝓝ˢ D, U.indicator κ q = 1 := by
  obtain ⟨h₁,h₂,h₃⟩ := smooth_zero_extension ho hc hk
  refine ⟨h₁,h₂,h₃,?_⟩
  filter_upwards [ho.mem_nhdsSet.mpr hs,he] with q hq h
  exact (indicator_of_mem hq κ).trans h

end Curvature.Registration
