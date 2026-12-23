import Curvature.Extension.Reference
import Curvature.Strategy.NormalGraph.SpaceData

/-!
# The selected fields below the extension threshold

Lemma `st:fd039-1:selected-fields`. Below the threshold the seed of the classical extension lies in
the domain of the selection. The joined fields are maximal vacuum initial data on `ℝ³` with
`I/2 ≤ h ≤ 3I/2`, and the tame estimates at every order give all weighted memberships.
-/

open Filter MeasureTheory Metric Set Curvature.Extension.Selection
open Curvature.Hilbert.ImplicitBall (pair pair_norm)
open scoped ENNReal ContDiff Manifold
noncomputable section

namespace Curvature.Strategy.NormalGraph
open Extension.Classical
open Extension.Classical.Boundary Extension.Classical.Low Extension.Classical.Residual
open Extension.Classical.Final (metricField metricField_apply)
open Weighted (MemWeighted)
open scoped Curvature.Extension.Radial.RightInverse
attribute [local instance] inputSpace correctionReal pairReal sourceReal paramSpace
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 600000

variable {c : Choices}

variable {S : Setup c} {d : Data}

/-- The free metric is the joined metric with the correction zero, so it is uniformly positive. -/
theorem free_elliptic (hd : d.δ ≤ ENNReal.ofReal S.δ₀) : Elliptic (d.gFree c) := by
  have hp : d.seedClass c ∈ closedBall 0 (threshold τ S.K S.M) := (S.low d hd).1
  have hs := S.estimates.sizes
  have hw : pair (0 : X) (d.seedClass c) ∈ admissible S.K S.M := hs.shifted hp
  have hy : pair (0 : Correction) (d.seedClass c) ∈ ball (0 : Input) τ :=
    hs.in_domain (Sizes.seed_small hw) (mem_closedBall_self hs.radius_pos.le)
  have h := joined_elliptic hy
  have he : d.joinedMetric c 0 = d.gFree c := by
    have h₀ : (0 : Extension.Classical.A Sym).representative = 0 := by
      have h := (0 : Extension.Classical.A Sym).representative_smul 0
      rwa [zero_smul,zero_smul] at h
    funext x
    change eSym + (d.seedClass c).fst.representative x +
      (0 : Extension.Classical.A Sym).representative x = eSym + d.qFree c x
    rw [h₀,Pi.zero_apply,add_zero,d.seedClass_fst]
  rwa [he] at h

variable (Z : ReferenceData S)

/-- The deviation of the joined metric and the joined second form lie in all weighted spaces. -/
theorem selected_memberships (j : ℕ) :
    MemWeighted ⊤ j (-1/2) (fun x => Z.g x - eSym) ∧ MemWeighted ⊤ j (-3/2) Z.k := by
  have hw : 2 ≤ j + 2 := by omega
  have h := (Z.conclusion.2.2.1 (j+2) hw).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Z.input.D_finite _))
  obtain ⟨h₁,h₂⟩ := ENNReal.add_lt_top.mp h
  have hs {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → F} (hf : ContDiff ℝ ∞ f)
      (m : ℕ) : Weighted.LocalSobolev ⊤ m f := Weighted.classical_localSobolev
    (hf.contDiffOn.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _))
  exact ⟨(mem_iff.mp ⟨hs (Z.fields.g_smooth.sub contDiff_const) _,h₁⟩).of_le (by omega),
    (mem_iff.mp ⟨hs Z.fields.k_smooth _,h₂⟩).of_le (by omega)⟩

/-- **Lemma** `st:fd039-1:selected-fields`. The setup S fixes the choices of the extension theorem
and its threshold, and `Z` is an admissible pair with `D₀ < δ_*`. The seed is in the open ball of
the selection. -/
theorem selected_fields :
    let d := Z.input
    let D := Z.selected
    (Elliptic (d.gFree c) ∧ ∀ x, (matrixField (d.gFree c) x).PosDef) ∧
    ‖d.seedClass c‖ < threshold τ S.K S.M ∧
    (D.input = d ∧ d.δ ≤ ENNReal.ofReal S.δ₀ ∧
      supConstant * S.C_low * d.δ.toReal ≤ (2 * 4 * 1 : ℝ)⁻¹ ∧
      D.z = selected S.s (d.seedClass c) ∧
      SmoothPair D.joined (fun x => Z.g x - eSym) Z.k) ∧
    SpaceData (metricField Z.g) (metricField Z.k) ∧
    (∀ x v : X, 1/2 * ‖v‖^2 ≤ metricField Z.g x v v ∧ metricField Z.g x v v ≤ 3/2 * ‖v‖^2) ∧
    ∀ j, MemWeighted ⊤ j (-1/2) (fun x => Z.g x - eSym) ∧ MemWeighted ⊤ j (-3/2) Z.k := by
  have hd : Z.input.δ < ENNReal.ofReal S.δ₀ :=
    Z.strict.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have he := free_elliptic hd.le
  exact ⟨⟨he,fun x => he.positive x (mem_univ x)⟩,
    S.seed _ hd,
    ⟨rfl,hd.le,Z.selected.margin,rfl,Z.fields.joined_rep⟩,
    ⟨Z.metric,Z.length_complete,Cartesian.entries Z.fields.k_smooth,
      Final.metricField_symmetric _,Z.constraints⟩,Z.bounds,selected_memberships Z⟩

end Curvature.Strategy.NormalGraph
