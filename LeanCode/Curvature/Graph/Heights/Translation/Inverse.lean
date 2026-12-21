import Curvature.Graph.Heights.Translation.Bounds

/-!
# Inversion on the full model space and on the chosen ball

The global inverse fixes the same complement as the original map.
Consequently the restriction is a genuine change of coordinates
from the chosen open ball onto itself. The determinant estimates
are taken in dimension three.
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

theorem offset_small (hh : P.small h) (x : X) : ‖fderiv ℝ (P.offset h) x‖ ≤ 1/2 :=
  (P.offset_bound h x).trans hh

theorem invertible (hh : P.small h) (x : X) : (P.linear h x).IsInvertible := by
  obtain ⟨e,he,_⟩ := perturbation_equiv ((P.smooth_offset h).differentiable (by simp))
    (by norm_num) (P.offset_small hh) x
  exact ⟨e,he⟩

theorem inverse_norm (hh : P.small h) (x : X) : ‖(P.linear h x).inverse‖ ≤ 2 := by
  obtain ⟨e,he,hi⟩ := perturbation_equiv ((P.smooth_offset h).differentiable (by simp))
    (by norm_num) (P.offset_small hh) x
  rw [show P.linear h x = e.toContinuousLinearMap from he.symm,ContinuousLinearMap.inverse_equiv]
  exact hi.trans (by norm_num)

theorem det_bounds (hh : P.small h) (x : X) :
    1/8 ≤ |(P.linear h x).det| ∧ |(P.linear h x).det| ≤ (3/2)^3 := by
  obtain ⟨_,_,_,_,_,hb,_⟩ :=
    global_inverse (P.smooth_offset h) (by norm_num) (by norm_num) (P.offset_small hh)
  exact ⟨le_trans (by norm_num) (hb x).2.1,(hb x).2.2.trans (by norm_num)⟩

theorem dist_bounds (hh : P.small h) (x y : X) :
    1/2 * ‖x-y‖ ≤ ‖P.move h x - P.move h y‖ ∧
      ‖P.move h x - P.move h y‖ ≤ 3/2 * ‖x-y‖ := by
  have hh' := perturbation_dist ((P.smooth_offset h).differentiable (by simp)) (P.offset_small hh) x y
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num,show (1:ℝ)+1/2 = 3/2 by norm_num] at hh'
  exact hh'

theorem inverse_exists (hh : P.small h) :
    ∃ Q : X → X, Function.LeftInverse Q (P.move h) ∧ Function.RightInverse Q (P.move h) ∧
      ContDiff ℝ ∞ Q :=
  perturbation_inverse (P.smooth_offset h) (by norm_num) (by norm_num) (P.offset_small hh)

def undo (hh : P.small h) : X → X := (P.inverse_exists hh).choose

theorem undo_move (hh : P.small h) (x : X) : P.undo hh (P.move h x) = x :=
  (P.inverse_exists hh).choose_spec.1 x

theorem move_undo (hh : P.small h) (x : X) : P.move h (P.undo hh x) = x :=
  (P.inverse_exists hh).choose_spec.2.1 x

theorem smooth_undo (hh : P.small h) : ContDiff ℝ ∞ (P.undo hh) :=
  (P.inverse_exists hh).choose_spec.2.2

theorem undo_off (hh : P.small h) (hx : x ∉ tsupport P.η) : P.undo hh x = x := by
  have he := P.undo_move hh x
  rwa [P.move_off h hx] at he

theorem mem_move (hh : P.small h) (hx : x ∈ P.O) : P.move h x ∈ P.O := by
  by_contra hn
  have he := P.undo_off hh (fun h' => hn (P.support_η h'))
  rw [P.undo_move] at he
  exact hn (he ▸ hx)

theorem mem_undo (hh : P.small h) (hx : x ∈ P.O) : P.undo hh x ∈ P.O := by
  by_contra hn
  have he := P.move_off h (fun h' => hn (P.support_η h'))
  rw [P.move_undo] at he
  exact hn (he ▸ hx)

def change (hh : P.small h) : OpenPartialHomeomorph X X where
  toFun := P.move h
  invFun := P.undo hh
  source := P.O
  target := P.O
  map_source' _ := P.mem_move hh
  map_target' _ := P.mem_undo hh
  left_inv' x _ := P.undo_move hh x
  right_inv' x _ := P.move_undo hh x
  open_source := P.O.isOpen
  open_target := P.O.isOpen
  continuousOn_toFun := (P.move_smooth h).continuous.continuousOn
  continuousOn_invFun := (P.smooth_undo hh).continuous.continuousOn

theorem undo_deriv (hh : P.small h) (x : X) :
    fderiv ℝ (P.undo hh) x = (P.linear h (P.undo hh x)).inverse := by
  have he := fderiv_comp x ((P.move_smooth h).differentiable (by simp) (P.undo hh x))
    ((P.smooth_undo hh).differentiable (by simp) x)
  rw [show P.move h ∘ P.undo hh = id from funext (P.move_undo hh),fderiv_id] at he
  ext1 v
  exact ((P.invertible hh _).inverse_apply_eq.mpr (DFunLike.congr_fun he v)).symm

theorem undo_bound (hh : P.small h) (x : X) : ‖fderiv ℝ (P.undo hh) x‖ ≤ 2 := by
  rw [P.undo_deriv hh]
  exact P.inverse_norm hh _

theorem undo_det (hh : P.small h) (x : X) : |(fderiv ℝ (P.undo hh) x).det| ≤ 8 := by
  have he := fderiv_comp x ((P.move_smooth h).differentiable (by simp) (P.undo hh x))
    ((P.smooth_undo hh).differentiable (by simp) x)
  rw [show P.move h ∘ P.undo hh = id from funext (P.move_undo hh),fderiv_id] at he
  have hd : (P.linear h (P.undo hh x)).det * (fderiv ℝ (P.undo hh) x).det = 1 := by
    refine (LinearMap.det_comp _ _).symm.trans ?_
    exact (congrArg (fun L : X →L[ℝ] X => L.det) he.symm).trans LinearMap.det_id
  have hm := congrArg abs hd
  rw [abs_mul,abs_one] at hm
  linarith [mul_le_mul_of_nonneg_right (P.det_bounds hh (P.undo hh x)).1
    (abs_nonneg (fderiv ℝ (P.undo hh) x).det)]

end Curvature.Graph.Heights.Ball
