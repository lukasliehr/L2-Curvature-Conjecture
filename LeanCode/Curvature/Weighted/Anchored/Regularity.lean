import Curvature.Weighted.Anchored.Regularity.Gain
import Curvature.Sobolev.LocalSmoothness
import Curvature.Harmonic.Finish.Density

/-!
# Smooth representative of the anchored correction column

Step 3 of `st:fd204-1:anchored-correction`. Only local L² information
and the two first-order equations enter the regularity argument.
The local Hessian theorem uses ellipticity on compact neighbourhoods,
so pointwise positive definiteness is already sufficient.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Anchored
open Sobolev
open RicciCoordinates (Mat)
open Elliptic.DifferenceQuotient (matrixAction)

variable {q : X → Mat 3} {U F : X → X} {e : X}

theorem regularity_flux (hq : ContDiff ℝ ∞ q) (hp : ∀ x, (q x).PosDef)
    (hu : LocalSobolev ⊤ 1 U) (hf : ContDiff ℝ ∞ F) (hc : CurlFree U)
    (hd : NoDiv (Regularity.flux q U F)) :
    ∃ U' : X → X, ContDiff ℝ ∞ U' ∧ U' =ᵐ[volume] U := by
  have hh (m : ℕ) : LocalSobolev ⊤ (m+1) U := by
    induction m with
    | zero => exact hu
    | succ m ih =>
      have hF : LocalSobolev ⊤ (m+2) F :=
        classical_localSobolev (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).contDiffOn
      exact Regularity.gain hq hp ih hF hc hd
  have hs : AllLocalPartials ⊤ U := fun α =>
    (hh (degree α)).exists_deriv ⟨α,mem_indices.mpr (Nat.le_succ _)⟩
  obtain ⟨u,h,he,_⟩ := local_smoothness_total hu.localL2 hs
  rw [Opens.coe_top,Measure.restrict_univ] at he
  exact ⟨u,contDiffOn_univ.mp h,he⟩

theorem regularity (hq : ContDiff ℝ ∞ q) (hs : ∀ x, (q x).IsSymm)
    (hb : ∀ x, ‖q x - 1‖ ≤ 1/2) (hu : LocalSobolev ⊤ 2 U) (hc : CurlFree U)
    (hd : NoDiv (fun x => euclideanOperator (q x) (e + U x))) :
    ∃ U' : X → X, ContDiff ℝ ∞ U' ∧ U' =ᵐ[volume] U := by
  have hp (x) : (q x).PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr (hs x))
    intro w hw
    let v : X := WithLp.toLp 2 w
    have hv : v ≠ 0 := fun h => hw (congrArg WithLp.ofLp h)
    rw [star_trivial]
    exact (mul_pos (by norm_num : (0:ℝ) < 1-1/2) (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le
      (Harmonic.Finish.close_bounds (hb x) v).1
  let F := fun x => euclideanOperator (q x) e
  have hf : ContDiff ℝ ∞ F := ((matrixAction 3).contDiff.comp hq).clm_apply contDiff_const
  apply regularity_flux hq hp (hu.of_le (by decide)) hf hc
  have he : Regularity.flux q U F = fun x => euclideanOperator (q x) (e + U x) := by
    funext x
    rw [map_add,add_comm]
    rfl
  rwa [he]

end Curvature.Weighted.Anchored
