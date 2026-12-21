import Curvature.ScalarRegion.ClosedCuts.Faces
import Curvature.ScalarRegion.ClosedCuts.Current

/-!
# No input through the shrinking side

For `st:fm187-1:closed-scalar-cuts`, the negative raised covector is
zero or future causal. Testing the given speed inequality on this
vector gives the sign directly, without introducing a unit side normal.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.ScalarRegion
open Bel

namespace CutData

variable (R : CutData) {P : ChartPoint → row} {p : ChartPoint}

theorem future (hp : p ∈ R.O) : causal (R.g p) (R.T p) (R.T p) := by
  have hn := (R.unit p hp).trans_lt neg_one_lt_zero
  exact ⟨fun h => by simp [h] at hn,hn.le,hn⟩

theorem current_causal (hp : p ∈ R.O)
    (hP : ∀ Y, causal (R.g p) (R.T p) Y → 0 ≤ P p Y) (hne : R.current P p ≠ 0) :
    causal (R.g p) (R.T p) (R.current P p) := by
  let J := R.current P p
  let T := R.T p
  let q := P p T
  have hu : R.g p T T = -1 := R.unit p hp
  have ht : R.g p J T = -q := R.current_pair hp P _
  have hn : 0 ≤ q := hP _ (R.future hp)
  have hc : R.g p J J ≤ 0 := by
    by_contra! h
    let W := J - q • T
    have ho : R.g p W T = 0 := by
      rw [show W = J - q • T from rfl,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,hu,ht]
      ring
    have hw : R.g p W W = R.g p J J + q^2 := by
      unfold W
      simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,hu,ht,R.symm hp T J]
      ring
    let r := Real.sqrt (R.g p W W)
    have hsq : r^2 = R.g p W W :=
      Real.sq_sqrt (hw.symm ▸ (add_nonneg h.le (sq_nonneg q)))
    have hr : q < r := by nlinarith only [Real.sqrt_nonneg (R.g p W W),h,hw,hsq]
    have hr' := hn.trans_lt hr
    let Y := r • T + W
    have h₁ : R.g p Y T = -r := by
      simp [Y,map_add,map_smul,ho,hu]
    have h₂ : R.g p Y Y = 0 := by
      simp only [Y,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hu,R.symm hp T W,ho]
      linarith only [hsq]
    have hy : causal (R.g p) T Y :=
      ⟨fun he => by rw [he,map_zero,zero_apply] at h₁; linarith only [h₁,hr'],
        h₂.le,h₁.trans_lt (neg_neg_of_pos hr')⟩
    have hj : R.g p J Y ≤ 0 := (R.current_pair hp P Y).trans_le (neg_nonpos.mpr (hP _ hy))
    have hjw : R.g p J W = R.g p W W := by
      rw [hw,show W = J - q • T from rfl,map_sub,map_smul,smul_eq_mul,ht]
      ring
    rw [show Y = r • T + W from rfl,map_add,map_smul,ht,hjw,smul_eq_mul] at hj
    nlinarith only [hj,hsq,mul_pos hr' (sub_pos.mpr hr)]
  refine ⟨hne,hc,lt_of_le_of_ne (ht.trans_le (neg_nonpos.mpr hn)) fun he => ?_⟩
  exact (R.ortho_positive hp hu ((R.symm hp T J).trans he) hne).not_ge hc

end CutData

namespace Cut

variable {R : CutData} (c : Cut R) {P : ChartPoint → row} (A : R.Extension P)
    {p : ChartPoint}

def input (i : c.Index) := ∫ p in c.data.face i, max (c.data.action i A.V p) 0 ∂c.data.σ i
def output (i : c.Index) := ∫ p in c.data.face i, -c.data.action i A.V p ∂c.data.σ i

theorem action {i} (hp : p ∈ c.data.face i) :
    c.data.action i A.V p = R.density p * fderiv ℝ (c.f i) p (R.current P p) := by
  rw [Cuts.Data.action,A.value p (c.subset (c.face_D hp)),CutData.weighted,map_smul,smul_eq_mul]
  rfl

theorem side_trace (hn : ∀ p ∈ R.Ω, ∀ Y, causal (R.g p) (R.T p) Y → 0 ≤ P p Y) :
    c.input A c.side = 0 := by
  refine Eq.trans (setIntegral_congr_fun (c.data.compact_face c.side).measurableSet
    (g := fun _ => 0) ?_) (by simp)
  intro p hp
  have hO := c.face_O hp
  have he := c.side_zero hp.2.1 hp.2.2
  dsimp only
  rw [c.action A hp,max_eq_right]
  refine mul_nonpos_of_nonneg_of_nonpos (R.density_pos hO).le ?_
  by_cases hz : R.current P p = 0
  · rw [hz,map_zero]
  let J := R.current P p
  have hc := R.current_causal hO (hn _ (c.subset (c.face_D hp))) hz
  have hs : ‖J.2‖ < R.speed * J.1 := R.cone p hO he J hc
  have hi := abs_le.mp (abs_real_inner_le_norm p.2 J.2)
  rw [he] at hi
  rw [c.derivative_side]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (neg_le_iff_add_nonneg'.mp (hi.1.trans' (neg_le_neg
      (mul_le_mul_of_nonneg_left hs.le (R.remains _ hO.2).le))))

end Cut
end Curvature.ScalarRegion
