import Curvature.Initial.ShellRound.Formula
import Curvature.Initial.ShellRound.Slots

/-!
# Comparing ordered chart words and round frame entries

At order two the two linear slots and the acceleration of the
angular coordinate map contribute separately. Counting the
actual Cartesian and round entries gives the Hilbert norm.
-/

open Filter Metric Set Manifold
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Initial.ShellRound
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Label Plane)
open Local.Rotation (Index)
open RotationCharts (Q coords)
open Strip (Uniform)
open StripSelection (Frame phase)
open SelectedAngular (Seed)
open CutoffData (R)
open InverseJets (Source Target Letter Restricted coordinates arguments xAxis parameterAxis)
open ShellAngular (family)
open OverlapCylinder (shell center)
open Sobolev (axis directional)
open ShellInverse (angle rep)
open CapArea (frame)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {V : Seed} {w : Sphere} {x : Ambient} {j l : ℕ}

open ShellAngular (dd)
open ShellInverse (region open_region)
open Local.Rotation (patch project)
local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))
variable {K : ℝ} (i : Index)
    (hs : ∀ y : Ambient, ‖y‖ < 7/4 → ContMDiffAt I 𝓘(ℝ,ℝ) ∞ V (y,w))
    (hf : ContDiffOn ℝ ∞ (rep V i) region)
    (hw : w ∈ patch 0 i) (hx : ‖x‖ < 7/4)
    (h : ChartBound (rep V i) x (project i w.val) j K)

def factor := 1 + 2 * scale + (2 * scale)^2

theorem factor_one : 1 ≤ factor := by
  unfold factor
  linarith only [scale_one,sq_nonneg (2 * scale)]

include hw hx h hf

theorem zeroth (b : Fin j → Fin 3) (a : Fin 0 → Fin 2) :
    |entry V w b a x| ≤ K := by
  have hz : (x,project i w.val) ∈ region :=
    ⟨mem_ball_zero_iff.mpr hx,Local.Rotation.project_ball hw⟩
  have he : component V w a = fun y => rep V i (y,project i w.val) :=
    funext fun y => value i hw V y a
  rw [entry,he]
  exact h.word_bound hf hz b [] (by simp)

theorem first_order (b : Fin j → Fin 3) (a : Fin 1 → Fin 2) :
    |entry V w b a x| ≤ 2 * scale * K := by
  have hz : (x,project i w.val) ∈ region :=
    ⟨mem_ball_zero_iff.mpr hx,Local.Rotation.project_ball hw⟩
  have he : component V w a =ᶠ[𝓝 x] fun y =>
      fderiv ℝ (rep V i) (y,project i w.val) (0,first i w (a 0)) := by
    filter_upwards [isOpen_ball.mem_nhds hz.1] with y hy
    exact one i hw (hf.contDiffAt (open_region.mem_nhds ⟨hy,hz.2⟩)) a
  rw [entry,(derivative_congr he _).eq_of_nhds]
  exact h.one_slot hf hz b (first_le i w _)

include hs

theorem second_order (b : Fin j → Fin 3) (a : Fin 2 → Fin 2) :
    |entry V w b a x| ≤ 2 * scale * (2 * scale * K) + 2 * scale * K := by
  have hz : (x,project i w.val) ∈ region :=
    ⟨mem_ball_zero_iff.mpr hx,Local.Rotation.project_ball hw⟩
  let L := fun y => dd (rep V i) (y,project i w.val)
    (0,first i w (a 0)) (0,first i w (a 1))
  let T := fun y => fderiv ℝ (rep V i) (y,project i w.val) (0,second i w (a 0) (a 1))
  have hl : ContDiffOn ℝ ∞ L (ball (0:Ambient) (7/4)) :=
    ((smooth_slots hf hz.2).clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have ht : ContDiffOn ℝ ∞ T (ball (0:Ambient) (7/4)) :=
    (smooth_slot hf hz.2).clm_apply contDiffOn_const
  have he : component V w a =ᶠ[𝓝 x] fun y => L y + T y := by
    filter_upwards [isOpen_ball.mem_nhds hz.1] with y hy
    exact two (hs y (mem_ball_zero_iff.mp hy)) i hw
      (hf.contDiffAt (open_region.mem_nhds ⟨hy,hz.2⟩)) a
  rw [entry,(derivative_congr he _).eq_of_nhds,
    derivative_sum isOpen_ball hl ht _ hz.1,Pi.add_apply]
  exact (abs_add_le ..).trans (add_le_add
    (h.two_slots hf hz b (first_le i w _) (first_le i w _))
    (h.one_slot hf hz b (second_le i w _ _)))

theorem component_bound (hK : 0 ≤ K) (hl : l ≤ 2)
    (b : Fin j → Fin 3) (a : Fin l → Fin 2) :
    |entry V w b a x| ≤ factor * K := by
  interval_cases l
  · exact (zeroth i hf hw hx h b a).trans (le_mul_of_one_le_left hK factor_one)
  · refine (first_order i hf hw hx h b a).trans (mul_le_mul_of_nonneg_right ?_ hK)
    unfold factor
    linarith only [sq_nonneg (2 * scale)]
  exact (second_order i hs hf hw hx h b a).trans (by unfold factor; linarith only [hK])

omit hs hf hw hx h in
theorem length_le {K : ℝ} (hK : 0 ≤ K) (hl : l ≤ 2)
    (he : ∀ (b : Fin j → Fin 3) (a : Fin l → Fin 2), |entry V w b a x| ≤ K) :
    length V w j l x ≤ 2 * √((3:ℝ)^j) * K := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,le_trans (b := ∑ _ : Fin j → Fin 3, ∑ _ : Fin l → Fin 2, K^2)
    (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ => ?_) ?_⟩
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (he b a) 2
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  have he : (2:ℝ)^l ≤ 2^2 := pow_le_pow_right₀ one_le_two hl
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (sq_nonneg K))
    (by positivity : 0 ≤ (3:ℝ)^j)).trans_eq (by ring)

end Curvature.Initial.ShellRound
