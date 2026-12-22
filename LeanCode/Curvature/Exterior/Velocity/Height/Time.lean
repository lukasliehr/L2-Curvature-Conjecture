import Curvature.Exterior.Velocity.Height.Flat
import Curvature.Exterior.Velocity.Observer
import Curvature.Registration.SmallGraph.Bounds.Basic

/-!
# Time orientation and the quadratic time error

For `st:fd094-1:velocity`, first use closeness to the initial vector
to select the positive time component. Unit normalization then bounds
its deviation from one by the metric error and the square of the
spatial velocity.
-/

open Set
open scoped Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior.Velocity

open Einstein (X Sym eta entryNorm spacePart)
open RicciCoordinates (form)
open Sobolev (axis)
open Registration.SmallGraph.Bounds (space_le spatial_part_axis spatial_part_sub)

def heightThreshold (L K M M₀ : ℝ) :=
  min 1 (min ((1/2) / (L * (1 + 2*K))) ((1/4) / (M₀*K*M)))

def heightConstant (L K M M₀ : ℝ) := (L * (1 + 2*K))^2 + M₀ * M^2 + K

variable {L K M M₀ η a t n : ℝ} {G : Sym 4} {V : X}

theorem heightThreshold_pos (hL : 0 < L) (hK : 1 ≤ K) (hM : 1 ≤ M) (h₀ : 0 < M₀) :
    0 < heightThreshold L K M M₀ := by
  unfold heightThreshold
  positivity

theorem heightThreshold_le_one (L K M M₀ : ℝ) : heightThreshold L K M M₀ ≤ 1 :=
  min_le_left _ _

theorem heightConstant_pos (hL : 0 < L) (hK : 1 ≤ K) (hM : 1 ≤ M) (h₀ : 0 < M₀) :
    0 < heightConstant L K M M₀ :=
  add_pos (add_pos (sq_pos_of_pos (mul_pos hL (by positivity)))
    (mul_pos h₀ (sq_pos_of_pos (zero_lt_one.trans_le hM)))) (zero_lt_one.trans_le hK)

private theorem time_error {b D : ℝ} (hb : entryNorm (G - eta) ≤ b)
    (hM : ‖V‖ ≤ M) (hu : form G.val V V = -1) (hv : ‖V - axis 0‖ ≤ D) (ht : 1/2 ≤ V 0) :
    |V 0 - 1| ≤ D^2 + b * (M*M) := by
  have hb' : 0 ≤ b := (norm_nonneg _).trans hb
  have hg := (form_error hb V V).trans (mul_le_mul_of_nonneg_left
    (mul_self_le_mul_self (norm_nonneg _) hM) hb')
  rw [hu,flat_self,abs_le] at hg
  have hs := (space_le _).trans hv
  rw [spatial_part_sub,spatial_part_axis,sub_zero] at hs
  have hs' := pow_le_pow_left₀ (norm_nonneg _) hs 2
  calc
    _ ≤ |V 0 - 1| * |V 0 + 1| :=
      le_mul_of_one_le_right (abs_nonneg _) ((by linarith : 1 ≤ V 0 + 1).trans (le_abs_self _))
    _ = |(V 0)^2 - 1| := by rw [← abs_mul]; congr 1; ring
    _ ≤ _ := by
      rw [abs_le]
      constructor <;> linarith only [hg.1,hg.2,hs',sq_nonneg ‖spacePart V‖]

/-- Pointwise conclusions for the time column before integrating in
the original comparison time. -/
theorem time_estimate (hL : 0 < L) (hK : 1 ≤ K) (hM : 1 ≤ M) (h₀ : 0 < M₀)
    (hη : η ∈ Icc 0 (heightThreshold L K M M₀)) (ha : a ∈ Icc 0 (K*η)) (ht : t ≤ 2)
    (hb : entryNorm (G - eta) ≤ M₀*a) (hm : ‖V‖ ≤ M) (hu : form G.val V V = -1)
    (hv : ‖V - axis 0‖ ≤ L * (η + a*t)) (hn : n ∈ Icc (1/2:ℝ) 1)
    (hd : |1-n| ≤ K*η^2) :
    1/2 ≤ V 0 ∧ |n * V 0 - 1| ≤ heightConstant L K M M₀ * (a + η^2) ∧
      form G.val V (axis 0) ≤ -1/4 := by
  have hscale := le_min_iff.mp (le_min_iff.mp hη.2).2
  have h₁ := (le_div_iff₀ (by positivity : 0 < L * (1 + 2*K))).mp hscale.1
  have h₂ := (le_div_iff₀ (by positivity : 0 < M₀*K*M)).mp hscale.2
  have ha' := ha.1
  have hv' : ‖V - axis 0‖ ≤ L * (1 + 2*K) * η := by
    apply hv.trans
    have h := (mul_le_mul_of_nonneg_left ht ha.1).trans
      (mul_le_mul_of_nonneg_right ha.2 (by norm_num))
    linarith only [mul_le_mul_of_nonneg_left h hL.le]
  have htime : 1/2 ≤ V 0 := by
    have hc : |V 0 - 1| ≤ ‖V - axis 0‖ := by
      rw [← Real.norm_eq_abs,show V 0 - 1 = (V - axis 0 : X) 0 by simp [axis]]
      exact PiLp.norm_apply_le (V - axis 0 : X) 0
    linarith only [(abs_le.mp hc).1,hv',h₁]
  refine ⟨htime,?_,?_⟩
  · have hq := time_error hb hm hu hv' htime
    have hn' : 0 ≤ n := (by norm_num : (0:ℝ) ≤ 1/2).trans hn.1
    calc
      _ = |n * (V 0 - 1) - (1 - n)| := by congr 1; ring
      _ ≤ |n * (V 0 - 1)| + |1 - n| := abs_sub _ _
      _ ≤ |V 0 - 1| + K * η^2 := by
        rw [abs_mul,abs_of_nonneg hn']
        exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hn.2) hd
      _ ≤ _ := by
        unfold heightConstant
        linarith only [hq,show 0 ≤ ((L * (1 + 2*K))^2 + K)*a + M₀*M^2*η^2 by positivity]
  · have hg := (abs_le.mp (form_error hb V (axis 0))).2
    rw [flat_time,Sobolev.norm_axis,mul_one] at hg
    have h : M₀*a*‖V‖ ≤ M₀*(K*η)*M :=
      (mul_le_mul_of_nonneg_left hm (mul_nonneg h₀.le ha.1)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha.2 h₀.le)
          (zero_le_one.trans hM))
    linarith only [hg,h,h₂,htime]

end Curvature.Exterior.Velocity
