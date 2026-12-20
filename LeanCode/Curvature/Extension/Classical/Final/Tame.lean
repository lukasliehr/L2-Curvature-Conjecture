import Curvature.Extension.Classical.Final.Tame.Bounds
import Curvature.Extension.Classical.Boundary.Assembly.Fields

/-!
# Tame extension estimates at every integer order

Part 8, Theorem 42.12, item (3). The order w is written m+2 so the
same proof includes the endpoint w=2. The hypotheses keep the same
selected fields, the translated path bound and the annulus constant.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

namespace Curvature.Extension.Classical.Final

open Weighted Boundary
attribute [local instance] Residual.correctionReal Residual.pairReal

variable {c : Choices} {d : Data} {s : Low.Param → Correction}

theorem joined_path_le (c : Choices) (d : Data) (s : Low.Param → Correction)
    (m : ℕ) (α : JetIndex m) : ‖pathPartial (joinedPath c d s) α‖ ≤ pathSum c d s m :=
  le_trans (le_add_of_nonneg_left (norm_nonneg _))
    (Finset.single_le_sum (f := fun β : JetIndex m ↦ ‖pathPartial (correctionPath c d s) β‖ +
      ‖pathPartial (joinedPath c d s) β‖) (fun _ _ ↦ by positivity) (Finset.mem_univ α))

theorem tame_bound (w : Fields c d s) (m : ℕ) {C C' : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hb : pathSum c d s m ≤ C * (d.D m).toReal)
    (ha : AnnulusBound (fun x ↦ w.g x - eSym) w.k (m+2) c.α C' d.δ.toReal) :
    multiNorm ⊤ (m+2) (-1/2) (fun x ↦ w.g x - eSym) + multiNorm ⊤ (m+1) (-3/2) w.k ≤
      ENNReal.ofReal (tameConstant m C C') * d.D m := by
  let u := fun x ↦ w.g x - eSym
  let U := fun γ : JetIndex m ↦ pathPartial (joinedPath c d s) γ
  have he := ha.exterior w.joined_rep.upper w.k_smooth hC' ENNReal.toReal_nonneg
  have hf (γ : JetIndex m) : ‖U γ‖ ≤ C * (d.D m).toReal :=
    (joined_path_le c d s m γ).trans hb
  have hu := tame_sum (L := orderedLayout 2) (ν := -1/2) (m := m) (f := u)
    d w.joined_rep.upper hC hC' (fun γ ↦ (U γ).fst)
    (fun γ ↦ (w.joined_partial m γ).upper_ae)
    (fun γ ↦ (WithLp.norm_fst_le _ (U γ)).trans (hf γ))
    (fun β x hx ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (he β x hx))
  have hk := tame_sum (L := orderedLayout 1) (ν := -3/2) (m := m) (f := w.k)
    d w.k_smooth hC hC' (fun γ ↦ (U γ).snd)
    (fun γ ↦ (w.joined_partial m γ).lower_ae)
    (fun γ ↦ (WithLp.norm_snd_le _ (U γ)).trans (hf γ))
    (fun β x hx ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans
      (he ⟨β.val, Weighted.mem_indices.mpr ((Weighted.mem_indices.mp β.property).trans
        (Nat.le_succ _))⟩ x hx))
  refine (add_le_add hu hk).trans ?_
  have hK := termCost_nonneg m hC hC'
  rw [← add_mul, ← mul_assoc]
  apply mul_le_mul_left
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add
    (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)

end Curvature.Extension.Classical.Final
