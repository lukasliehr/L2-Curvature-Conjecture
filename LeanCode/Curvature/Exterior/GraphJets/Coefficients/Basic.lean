import Curvature.Exterior.GraphJets.Equation.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Coefficients of the maximal graph equation

For `st:fd094-1:graph-jets`, the value of the metric and the
spatial slope determine the principal coefficient. The source is
linear in the full first spacetime derivative of the metric, kept
separate from this pair. Matrix lengths use all entries.
-/

open Metric Set
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.GraphJets.Coefficients

open Einstein (X Mat SpatialVector eta)
open GraphBounds (induced tangent)
open RicciCoordinates (form)

abbrev State := Mat 4 × SpatialVector
abbrev Jet := Chart.Lin X (Chart.Form X)

def K : Set State := {P | P.1.IsSymm ∧ ‖P.1 - eta.val‖ ≤ 1/8 ∧ ‖P.2‖ ≤ 1/4}

def U : Set State := {P | P.1.det ≠ 0 ∧ (induced P.1 P.2).det ≠ 0}

def A (P : State) : Mat 3 := (induced P.1 P.2)⁻¹

private def conormal (p : SpatialVector) : X →L[ℝ] ℝ :=
  EuclideanSpace.proj 0 - (innerSL ℝ p).comp Einstein.CanonicalData.spatialOut

private def lower (u v : X) : Chart.Lin Jet (Chart.Lin X ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun Q := Chart.koszul Q u v
    map_add' := by
      intro B D
      apply ContinuousLinearMap.ext
      intro w
      simp only [Chart.koszul_apply,add_apply]
      ring
    map_smul' := by
      intro a B
      apply ContinuousLinearMap.ext
      intro w
      simp only [Chart.koszul_apply,smul_apply,smul_eq_mul,RingHom.id_apply]
      ring }

def J (P : State) : Chart.Lin Jet ℝ :=
  -(∑ i, ∑ k, A P i k • (conormal P.2).comp ((form P.1).inverse.comp
    (lower (tangent P.2 i) (tangent P.2 k))))

theorem J_apply (P : State) (Q : Jet) :
    J P Q = -(∑ i, ∑ k, A P i k * θ P.2 ((form P.1).inverse
      (Chart.koszul Q (tangent P.2 i) (tangent P.2 k)))) := by
  simp only [J,neg_apply,sum_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply]
  rfl

theorem K_compact : IsCompact K := by
  letI : ProperSpace (Mat 4) := FiniteDimensional.proper_real _
  have hs : IsClosed {P : State | P.1.IsSymm} :=
    isClosed_eq continuous_fst.matrix_transpose continuous_fst
  have hb := (isCompact_closedBall eta.val (1/8)).prod
    (isCompact_closedBall (0 : SpatialVector) (1/4))
  simpa only [closedBall,dist_eq_norm,sub_zero] using! hb.inter_left hs

theorem K_subset : K ⊆ U := by
  rintro ⟨G,p⟩ ⟨hs,hg,hp⟩
  change ‖G - eta.val‖ ≤ 1/8 at hg
  have hB : Einstein.entryNorm (Einstein.symmetric G hs - eta) ≤ 1/2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Einstein.entryNorm_sq]
    have h := pow_le_pow_left₀ (norm_nonneg _) (hg.trans (by norm_num : (1:ℝ)/8 ≤ 1/2)) 2
    rw [frobenius_norm_sq] at h
    exact h
  have hi : (form G).IsInvertible := (Comparison.close_inverse hB).1
  have hd := Chart.gram_det_ne_zero hi (RicciCoordinates.basis 4)
  rw [RicciCoordinates.gram_form] at hd
  exact ⟨hd,isUnit_iff_ne_zero.mp ((induced G p).isUnit_iff_isUnit_det.mp
    (GraphBounds.compact_range hg hp).2)⟩

end Curvature.Exterior.GraphJets.Coefficients
