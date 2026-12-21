import Curvature.Weighted.Elliptic.GraphRecovery.Error
import Curvature.Weighted.Elliptic.GraphRecovery.Frozen

/-!
# Both fourth-power estimates on individual partition members

Combine the lower-order estimate and the uniform freezing argument
for `st:fm016-3:graph-recovery`. Only the recovery direction needs
a finite norm of the source. Its actual norm is used for membership
before passing to uniform bounds.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Weighted.Elliptic
open Harmonic (metricMatrix)
open Harmonic.MetricChange (jac changed)
open Extension.Ball.Density (D₁)
open RicciCoordinates (Mat)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
open Extension.Ball.Density (D₂)
open Green (covectorLength)
open Sobolev (axis)
open Mixed (unitIndex)

open GraphRecovery (density)

namespace CoreAtlas
variable (A : CoreAtlas M) (q : A.Index) (Λ : ℝ) (B W : ℝ≥0∞)
    {δ : ℝ} (hd : δ ∈ Ico (-1/2:ℝ) 0)

def recoveryCost := A.freezeCost q Λ B *
  (A.errorCost q Λ B W hd + density Λ + A.lowBudget Λ hd)

def forwardFourthCost := density Λ * (A.errorCost q Λ B W hd + ENNReal.ofReal (√3 * Λ))

def graphCost := 1 + ∑ q, (A.recoveryCost q Λ B W hd + A.forwardFourthCost q Λ B W hd)

theorem graphCost_one : 1 ≤ A.graphCost Λ B W hd := le_self_add

theorem graphCost_finite {W : ℝ≥0∞} (hW : W < ⊤) : A.graphCost Λ B W hd < ⊤ := by
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,ENNReal.sum_lt_top.mpr fun i _ => ?_⟩
  have hh := A.lowBudget_finite Λ hd
  have hf := A.freezeCost_finite i Λ B
  have he := A.errorCost_finite i Λ B hd hW
  have hc : density Λ < ⊤ := ENNReal.ofReal_lt_top
  unfold recoveryCost forwardFourthCost
  finiteness

end CoreAtlas

namespace AtlasData
variable [MeasurableSpace M] [BorelSpace M] (A : AtlasData hg) {u V : M → ℝ}
    (q : A.Index) {δ : ℝ} (hd : δ ∈ Ico (-1/2:ℝ) 0) {B W : ℝ≥0∞}

theorem localized_source_norm (hV : A.Mixed V) (hu : LocalScalar 2 u) :
    eLpNorm (A.leading q u) 4 volume ≤ eLpNorm (A.remainder q V u) 4 volume +
      eLpNorm (A.scalarPiece (operator hg V u) q) 4 volume ∧
    eLpNorm (A.scalarPiece (operator hg V u) q) 4 volume ≤
      eLpNorm (A.remainder q V u) 4 volume + eLpNorm (A.leading q u) 4 volume := by
  have hf := A.scalarPiece_measurable q (operator_measurable hg (A.source_local hV.weighted).1 hu)
  have hh := A.leading_measurable q hu
  have h₁ := eLpNorm_sub_le (hh.add hf) hf (by norm_num : (1:ℝ≥0∞) ≤ 4)
  have h₂ := eLpNorm_sub_le (hh.add hf) hh (by norm_num : (1:ℝ≥0∞) ≤ 4)
  rw [add_sub_cancel_right] at h₁
  rw [add_sub_cancel_left] at h₂
  exact ⟨h₁,h₂⟩

theorem gradient_piece_four (hu : A.MemScalar 2 δ u) :
    eLpNorm (gradient ⊤ (A.scalarPiece u q)) 4 volume ≤
      A.lowBudget A.Λ hd * A.scalarNorm 2 δ u :=
  (Finset.single_le_sum (f := fun i => eLpNorm (gradient ⊤ (A.scalarPiece u i)) 4 volume)
    (fun _ _ => zero_le) (Finset.mem_univ q)).trans (A.low_control hd hu).2.2

theorem recovery_chart (hV : A.Mixed V) (hle : A.Bg ≤ B)
    (hW : eLpNorm V 4 A.μ ≤ W) (hb : B < ⊤) (hu : A.MemScalar 2 δ u)
    (hf : eLpNorm (operator hg V u) 4 A.μ < ⊤) :
    eLpNorm (hessian ⊤ (A.scalarPiece u q)) 4 volume ≤ A.recoveryCost q A.Λ B W hd *
      (eLpNorm (operator hg V u) 4 A.μ + A.scalarNorm 2 δ u) := by
  have hz := A.scalarPiece_local hu.1 q
  have hi := A.localized_source_norm q hV hu.1
  have he := A.remainder_norm hd q hV hle le_rfl hb hu
  have hv := A.piece_four q (operator hg V u)
  have hh : MemLp (A.leading q u) 4 volume := by
    refine ⟨A.leading_measurable q hu.1,hi.1.trans_lt (ENNReal.add_lt_top.mpr ⟨?_,?_⟩)⟩
    · exact he.trans_lt (ENNReal.mul_lt_top (A.errorCost_finite q A.Λ B hd hV.fourth.2) hu.2)
    · exact hv.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)
  have hd' : MemLp (gradient ⊤ (A.scalarPiece u q)) 4 volume := by
    have hm := (hz.of_le (by decide : 1 ≤ 2)).gradient_local.aestronglyMeasurable
    rw [vol_top] at hm
    exact ⟨hm,(A.gradient_piece_four q hd hu).trans_lt
      (ENNReal.mul_lt_top (A.lowBudget_finite _ hd) hu.2)⟩
  have h := A.frozen_recovery q hb hle hz hh hd' (A.piece_hessian_off q hu.1)
  have hl := hi.1.trans (add_le_add (A.remainder_norm hd q hV hle hW hb hu) hv)
  refine h.trans ((mul_le_mul_right (add_le_add hl (A.gradient_piece_four q hd hu)) _).trans ?_)
  rw [CoreAtlas.recoveryCost,mul_assoc (A.freezeCost _ _ _),add_mul,add_mul]
  exact mul_le_mul_right (add_le_add (add_le_add (mul_le_mul_right le_add_self _)
    (mul_le_mul_right le_self_add _)) (mul_le_mul_right le_add_self _)) _

theorem forward_chart (hV : A.Mixed V) (hle : A.Bg ≤ B)
    (hW : eLpNorm V 4 A.μ ≤ W) (hb : B < ⊤) (hu : A.MemScalar 2 δ u) :
    eLpNorm (A.ζ q * operator hg V u) 4 A.μ ≤
      A.forwardFourthCost q A.Λ B W hd * (A.fourth u + A.scalarNorm 2 δ u) := by
  have hi := (A.localized_source_norm q hV hu.1).2.trans
    (add_le_add (A.remainder_norm hd q hV hle hW hb hu) (A.leading_norm q hu.1))
  refine (A.piece_scalar_norm _ q 4).trans ((mul_le_mul_right hi _).trans ?_)
  rw [CoreAtlas.forwardFourthCost,mul_assoc (density A.Λ),add_mul]
  refine mul_le_mul_right (add_le_add (mul_le_mul_right le_add_self _)
    (mul_le_mul_right (le_trans ?_ le_self_add) _)) _
  exact Finset.single_le_sum (f := fun i => eLpNorm (hessian ⊤ (A.scalarPiece u i)) 4 volume)
    (fun _ _ => zero_le) (Finset.mem_univ q)

end AtlasData
end Curvature.Weighted.Elliptic
