import Curvature.Weighted.Elliptic.Buffer.Geometry
import Curvature.Weighted.ScalarWeak
import Curvature.Elliptic.DifferenceQuotient.LocalHessian

/-!
# Local coefficient bounds on the prescribed compact buffer

Lemma 16.12 (`st:fd016-1:recover-buffer`). The first derivative is
the classical Hilbert tuple at every point. The second derivative
uses the ordered weak array on the ambient open domain.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix Matrix.Norms.Frobenius
open scoped Real RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Elliptic

open RicciCoordinates (Mat density)
open Sobolev (classicalGradient)

namespace Buffer

variable {U V : Region} {K : Set X} {g : X → Mat 3} {Z f u : X → ℝ} {Λ M₁ M₀ : ℝ}

def Comparable (g : X → Mat 3) (S : Set X) (Λ : ℝ) :=
  ∀ x ∈ S, ∀ v : X, Λ⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ g x *ᵥ v.ofLp ∧
    v.ofLp ⬝ᵥ g x *ᵥ v.ofLp ≤ Λ * ‖v‖^2

theorem compact_comparison (hc : IsCompact K) (hs : K ⊆ U) (hg : Geometric.Metric U g) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ Comparable g K Λ := by
  obtain ⟨a,b,ha,_,he⟩ := Curvature.Elliptic.DifferenceQuotient.compact_ellipticity hc
    (hg.smooth.continuousOn.mono hs) (fun _ hx => hg.positive _ (hs hx))
  let C := max 1 (max a⁻¹ b)
  have hc' : 1 ≤ C := le_max_left _ _
  have hl : C⁻¹ ≤ a := by
    rw [inv_le_comm₀ (one_pos.trans_le hc') ha]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hu : b ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hc',fun x hx v => ?_⟩
  rw [matrix_form_inner,real_inner_comm]
  exact ⟨(mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans (he x hx v).1,
    (he x hx v).2.trans (mul_le_mul_of_nonneg_right hu (sq_nonneg _))⟩

theorem compact_bounds (hc : IsCompact K) (hs : K ⊆ U)
    (hg : Geometric.Metric U g) (hz : ContDiffOn ℝ ∞ Z U) :
    ∃ M₁ M₂ M₀ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ M₀ ∧
      (∀ x ∈ K, ‖classicalGradient g x‖ ≤ M₁) ∧
      (∀ x ∈ K, |Z x| ≤ M₀) ∧
      eLpNorm (classicalGradient g) ⊤ (volume.restrict K) ≤ ENNReal.ofReal M₁ ∧
      eLpNorm (ordered U 2 g) 2 (volume.restrict K) ≤ ENNReal.ofReal M₂ ∧
      eLpNorm Z 2 (volume.restrict K) ≤ ENNReal.ofReal M₀ := by
  have hd : ContinuousOn (classicalGradient g) U :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i =>
      (hg.smooth.continuousOn_fderiv_of_isOpen U.isOpen (by simp)).clm_apply continuousOn_const)
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn (hd.mono hs)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (hz.continuousOn.mono hs)
  have h₀ := Sobolev.memLp_two_of_continuousOn (μ := volume) hz.continuousOn hs hc
  have h₂ := (classical_localSobolev (hg.smooth.of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))).ordered_local le_rfl _ hs hc
  let L := eLpNorm Z 2 (volume.restrict K)
  refine ⟨max 0 D,(eLpNorm (ordered U 2 g) 2 (volume.restrict K)).toReal,max B L.toReal,
    le_max_left _ _,ENNReal.toReal_nonneg,ENNReal.toReal_nonneg.trans (le_max_right _ _),
    fun x hx => (hD x hx).trans (le_max_right _ _),fun x hx =>
      (Real.norm_eq_abs _).ge.trans ((hB x hx).trans (le_max_left _ _)),?_,
    (ENNReal.ofReal_toReal h₂.2.ne).symm.le,?_⟩
  · exact eLpNormEssSup_le_of_ae_bound ((ae_restrict_mem hc.measurableSet).mono
      fun x hx => (hD x hx).trans (le_max_right _ _))
  · exact (ENNReal.ofReal_toReal h₀.2.ne).symm.le.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

theorem bounds (hc : IsCompact K) (hn : K.Nonempty) (hs : K ⊆ U)
    (hg : Geometric.Metric U g) (hz : ContDiffOn ℝ ∞ Z U) :
    ∃ Λ M₁ M₂ M₀ : ℝ, 1 ≤ Λ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ M₀ ∧
      Comparable g (plus U K) Λ ∧
      (∀ x ∈ plus U K, ‖classicalGradient g x‖ ≤ M₁) ∧
      (∀ x ∈ plus U K, |Z x| ≤ M₀) ∧
      eLpNorm (classicalGradient g) ⊤ (volume.restrict (plus U K)) ≤ ENNReal.ofReal M₁ ∧
      eLpNorm (ordered U 2 g) 2 (volume.restrict (plus U K)) ≤ ENNReal.ofReal M₂ ∧
      eLpNorm Z 2 (volume.restrict (plus U K)) ≤ ENNReal.ofReal M₀ := by
  obtain ⟨A,hA,hg'⟩ := compact_comparison (compact U hc) (inside hc hn hs) hg
  obtain ⟨B,D,E,hB,hD,hE,h⟩ := compact_bounds (compact U hc) (inside hc hn hs) hg hz
  exact ⟨A,B,D,E,hA,hB,hD,hE,hg',h⟩

end Buffer
end Curvature.Weighted.Elliptic
