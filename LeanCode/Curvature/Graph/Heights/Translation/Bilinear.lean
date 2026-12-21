import Curvature.Graph.Heights.Translation.Weak

/-!
# Bilinear bounds for the transformed first and second derivatives

Separate the change of argument from the changes of the two input
slots. Both slot errors use the derivative at the original point.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Heights.Ball
open WaveAtlas (Layout Selection CollarParameters)
open Labels (Index label working)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} {S : Selection p E} {i : Index S}
    (P : Ball S i) {h x : X}

set_option backward.isDefEq.respectTransparency false

namespace Slots

abbrev End := X →L[ℝ] X
abbrev Pair := X →L[ℝ] End

def pre (L R : End) (H : Hess) : Hess :=
  ((ContinuousLinearMap.compL ℝ X X ℝ).flip R).comp (H.comp L)

def post (Q : Pair) (A : Slope) : Hess :=
  ((ContinuousLinearMap.compL ℝ X X ℝ) A).comp Q

theorem pre_apply (L R : End) (H : Hess) (v w : X) :
    pre L R H v w = H (L v) (R w) := rfl

theorem pre_bound {L R : End} {a b : ℝ} (ha : ‖L‖ ≤ a) (hb : ‖R‖ ≤ b) (H : Hess) :
    ‖pre L R H‖ ≤ a*b*‖H‖ := by
  have ha' := (norm_nonneg L).trans ha
  have hb' := (norm_nonneg R).trans hb
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [pre_apply]
  refine ((H (L v)).le_opNorm (R w)).trans ?_
  calc
    _ ≤ (‖H‖ * (a * ‖v‖)) * (b * ‖w‖) := by
      exact mul_le_mul ((H.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (L.le_of_opNorm_le ha _) (norm_nonneg _)))
        (R.le_of_opNorm_le hb _) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem post_bound {Q : Pair} {a : ℝ} (ha : ‖Q‖ ≤ a) (A : Slope) :
    ‖post Q A‖ ≤ a*‖A‖ := by
  have ha' := (norm_nonneg Q).trans ha
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖A.comp (Q v)‖ ≤ _
  refine (A.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_left
    (Q.le_of_opNorm_le ha _) (norm_nonneg _)).trans_eq ?_)
  ring

theorem first_error {L : End} {a : ℝ} (hL : ‖L‖ ≤ 2)
    (ha : ‖L - ContinuousLinearMap.id ℝ X‖ ≤ a) (A B : Slope) :
    ‖A.comp L - B‖ ≤ 2 * ‖A-B‖ + a * ‖B‖ := by
  have he : A.comp L - B = (A-B).comp L + B.comp (L - ContinuousLinearMap.id ℝ X) := by
    ext1 v
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      sub_apply,add_apply,map_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [mul_comm]
    exact ((A-B).opNorm_comp_le L).trans (mul_le_mul_of_nonneg_left hL (norm_nonneg _))
  · rw [mul_comm]
    exact (B.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))

theorem second_error {L : End} {a : ℝ} (hL : ‖L‖ ≤ 2)
    (ha : ‖L - ContinuousLinearMap.id ℝ X‖ ≤ a) (U V : Hess) :
    ‖pre L L U - V‖ ≤ 4 * ‖U-V‖ + (3*a) * ‖V‖ := by
  let I := ContinuousLinearMap.id ℝ X
  have he : pre L L U - V = pre L L (U-V) + (pre (L-I) L V + pre I (L-I) V) := by
    ext v w
    simp only [I,pre_apply,sub_apply,add_apply,
      ContinuousLinearMap.id_apply,map_sub]
    abel
  have hi : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  rw [he]
  refine (norm_add_le (pre L L (U-V)) (pre (L-I) L V + pre I (L-I) V)).trans ?_
  apply add_le_add
  · exact (pre_bound hL hL (U-V)).trans_eq (by ring)
  · refine (norm_add_le (pre (L-I) L V) (pre I (L-I) V)).trans ?_
    exact (add_le_add (pre_bound ha hL V) (pre_bound hi ha V)).trans_eq (by ring)

end Slots

theorem movedFirst_error (hh : P.small h) (A : X → Slope) (x : X) :
    ‖(P.movedFirst h A - A) x‖ ≤ 2 * ‖(A ∘ P.move h - A) x‖ + (‖h‖ * P.Dη) * ‖A x‖ :=
  Slots.first_error ((P.linear_norm hh x).trans (by norm_num)) (P.linear_bound h x)
    (A (P.move h x)) (A x)

private theorem add_sub_norm {V : Type*} [NormedAddCommGroup V] (a b c : V) :
    ‖a + b - c‖ ≤ ‖a-c‖ + ‖b‖ := by
  rw [show a+b-c = (a-c)+b by abel]
  exact norm_add_le _ _

theorem movedSecond_error (hh : P.small h) (A : X → Slope) (H : X → Hess) (x : X) :
    ‖(P.movedSecond h A H - H) x‖ ≤ 4 * ‖(H ∘ P.move h - H) x‖ +
      (3 * (‖h‖ * P.Dη)) * ‖H x‖ + (‖h‖ * P.Hη) * ‖(A ∘ P.move h) x‖ := by
  let L := P.linear h x
  change ‖Slots.pre L L (H (P.move h x)) + Slots.post (P.secondMap h x) (A (P.move h x)) - H x‖ ≤ _
  exact (add_sub_norm (Slots.pre L L (H (P.move h x)))
    (Slots.post (P.secondMap h x) (A (P.move h x))) (H x)).trans (add_le_add
    (Slots.second_error ((P.linear_norm hh x).trans (by norm_num)) (P.linear_bound h x) _ _)
    (Slots.post_bound (P.second_bound h x) _))

end Curvature.Graph.Heights.Ball
