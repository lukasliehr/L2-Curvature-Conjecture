import Curvature.Initial.BranchEnergy.Correction
import Curvature.Initial.BranchProducts

/-!
# Absorbing the coefficient term

Every constant is fixed independently of the upper time. All
quantities to be absorbed are real norms of continuous paths.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.BranchEnergy
open PlanarHeat (I)
open BranchProducts (cost)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 480000

def threshold : ℝ := (104 * cost)⁻¹
def constant : ℝ := 104

theorem threshold_pos : 0 < threshold := by
  have hc := zero_lt_one.trans_le BranchProducts.one
  unfold threshold
  positivity

theorem constant_one : 1 ≤ constant := by norm_num [constant]

namespace Path
variable {r σ : ℝ} (p g : Path r) (F W : Fin 2 → Path r)

def Equation : Prop :=
  ∀ t ∈ I r, p.residual t =
    (∑ i, divPart i ((W i).val t + (F i).val t)) + negHalf (g.val t)

theorem divergence (t : ℝ) :
    negHalf ((correction F).val t) - Δ ((correction F).val t) =
      ∑ i, divPart i ((F i).val t) := by
  simp only [correction,add,resolve,Function.comp_apply,map_add,Fin.sum_univ_two]
  rw [← shifted_B,← shifted_B]
  unfold negHalf
  abel

theorem reduced (he : Equation p g F W) (t : ℝ) (ht : t ∈ I r) :
    let q := (correction F).add (correction W)
    p.residual t = negHalf (q.val t) - Δ (q.val t) + negHalf (g.val t) := by
  intro q
  rw [he t ht]
  simp only [q,add,map_add,Finset.sum_add_distrib,← divergence]
  abel

theorem estimate (hr : -1 ≤ r) (ht : r ≤ 2) (hp : p.val (-2) = 0)
    (hf : ∀ i, (F i).val (-2) = 0) (hw : ∀ i, (W i).val (-2) = 0)
    (he : Equation p g F W) (hσ : 0 ≤ σ) (hs : σ ≤ threshold)
    (hrow : ∀ i, Row (W i) p (cost * σ)) :
    p.Z ≤ constant * (flux F + g.bulk (-1/2)) := by
  have h₀ : -2 < r := by linarith
  have hc := zero_lt_one.trans_le BranchProducts.one
  have hq : ((correction F).add (correction W)).val (-2) = 0 := by
    simp [add,correction_zero hf,correction_zero hw]
  have h₁ := p.reduction _ g h₀ ht hp hq (reduced p g F W he)
  have h₂ := (correction F).Z_add (correction W) h₀.le
  have h₃ := correction_flux F h₀.le hf
  have h₄ := correction_rows p W h₀.le (mul_nonneg hc.le hσ) hrow
  have h₅ : 104 * cost * σ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 104 * cost)).trans_eq
      (mul_inv_cancel₀ (by positivity))
  have h₆ := mul_le_mul_of_nonneg_right h₅ (p.Z_nonneg h₀.le)
  unfold constant
  linarith only [h₁,h₂,h₃,h₄,h₆,g.bulk_nonneg (-1/2)]

end Path
end Curvature.Initial.BranchEnergy
