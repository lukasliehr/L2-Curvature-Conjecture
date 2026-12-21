import Curvature.Restart.RadialEnd.Radius
import Curvature.Weighted.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Radial identification of exteriors

Lemma 134.10 (`st:fm205-2:radial-end`). Both identifications use
one radial map and one inverse. The source and target are open, so
the chart smoothness is ordinary ambient smoothness at every point.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Restart.RadialEnd
open Weighted (X exterior)

def radial (φ : ℝ → ℝ) (x : X) := (φ ‖x‖ / ‖x‖) • x

theorem norm_radial {φ : ℝ → ℝ} {x : X} (hx : 0 < ‖x‖) (hφ : 0 < φ ‖x‖) :
    ‖radial φ x‖ = φ ‖x‖ := by
  rw [radial,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hx.ne']

theorem radial_inverse (φ : ℝ ≃ₜ ℝ) {x : X} (hx : 0 < ‖x‖) (hφ : 0 < φ ‖x‖) :
    radial φ.symm (radial φ x) = x := by
  rw [radial,norm_radial hx hφ,φ.symm_apply_apply,radial,smul_smul,
    div_mul_div_cancel₀ hφ.ne',div_self hx.ne',one_smul]

theorem smooth_radial {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {r : ℝ} (hr : 0 < r) :
    ContDiffOn ℝ ∞ (radial φ) (exterior r) := by
  apply (exterior r).isOpen.contDiffOn_iff.mpr
  intro x hx
  have ht := hr.trans (show r < ‖x‖ from hx)
  have hn : ContDiffAt ℝ ∞ (norm : X → ℝ) x := contDiffAt_norm ℝ (norm_pos_iff.mp ht)
  exact (((hφ.contDiffAt.comp x hn).div hn ht.ne').smul contDiffAt_id)

variable {b : ℝ}

def chart (hb : 1 < b) (r : ℝ) (hr : 0 < r) (ht : 0 < radius b r) :
    OpenPartialHomeomorph X X where
  source := exterior r
  target := exterior (radius b r)
  toFun := radial (line hb)
  invFun := radial (line hb).symm
  map_source' x hx := by
    have hu := increasing hb (show r < ‖x‖ from hx)
    change radius b r < ‖radial (line hb) x‖
    exact hu.trans_eq (norm_radial (φ := line hb) (hr.trans hx) (ht.trans hu)).symm
  map_target' x hx := by
    have hu := (inverse_lt_iff hb r ‖x‖).mpr hx
    change r < ‖radial (line hb).symm x‖
    rwa [norm_radial (ht.trans hx) (hr.trans hu)]
  left_inv' x hx := radial_inverse (line hb) (hr.trans hx) (ht.trans (increasing hb hx))
  right_inv' x hx := radial_inverse (line hb).symm (ht.trans hx)
    (hr.trans ((inverse_lt_iff hb r ‖x‖).mpr hx))
  open_source := (exterior r).isOpen
  open_target := (exterior (radius b r)).isOpen
  continuousOn_toFun := (smooth_radial (radius_smooth b) hr).continuousOn
  continuousOn_invFun := (smooth_radial (inverse_smooth hb) ht).continuousOn

def extended (hb : 1 < b) : OpenPartialHomeomorph X X :=
  chart hb (b-1/2) (by linarith) (by rw [lower]; norm_num)

def exteriorMap (hb : 1 < b) : OpenPartialHomeomorph X X :=
  chart hb b (zero_lt_one.trans hb) (by rw [initial]; norm_num)

variable (hb : 1 < b)
include hb

theorem extended_target : (extended hb).target = (exterior (1/2) : Set X) := by
  change (exterior (radius b (b-1/2)) : Set X) = _
  rw [lower]

theorem exterior_target : (exteriorMap hb).target = (exterior 1 : Set X) := by
  change (exterior (radius b b) : Set X) = _
  rw [initial]

theorem fixed {x : X} (hx : b+1 ≤ ‖x‖) : exteriorMap hb x = x := by
  have ht : 0 < ‖x‖ := by linarith
  change (radius b ‖x‖ / ‖x‖) • x = _
  rw [unchanged hx,div_self ht.ne',one_smul]

theorem fixed_inverse {x : X} (hx : b+1 ≤ ‖x‖) : (exteriorMap hb).symm x = x := by
  have hm : x ∈ (exteriorMap hb).source := (by linarith : b < ‖x‖)
  exact (congrArg (exteriorMap hb).symm (fixed hb hx)).symm.trans ((exteriorMap hb).left_inv hm)

theorem radial_end :
    (exteriorMap hb).source = (exterior b : Set X) ∧
    (exteriorMap hb).target = (exterior 1 : Set X) ∧
    (extended hb).source = (exterior (b-1/2) : Set X) ∧
    (extended hb).target = (exterior (1/2) : Set X) ∧
    ⇑(exteriorMap hb) = ⇑(extended hb) ∧ ⇑(exteriorMap hb).symm = ⇑(extended hb).symm ∧
    StrictMono (radius b) ∧
    ContDiffOn ℝ ∞ (extended hb) (extended hb).source ∧
    ContDiffOn ℝ ∞ (extended hb).symm (extended hb).target ∧
    ContDiffOn ℝ ∞ (exteriorMap hb) (exteriorMap hb).source ∧
    ContDiffOn ℝ ∞ (exteriorMap hb).symm (exteriorMap hb).target ∧
    (∀ x, b+1 ≤ ‖x‖ → exteriorMap hb x = x) ∧
    (∀ x, 2*b ≤ ‖x‖ → exteriorMap hb x = x) ∧
    (∀ x, b+2 ≤ ‖x‖ → exteriorMap hb x = x) := by
  refine ⟨rfl,exterior_target hb,rfl,extended_target hb,rfl,rfl,increasing hb,
    smooth_radial (radius_smooth b) (by linarith : 0 < b-1/2),?_,
    smooth_radial (radius_smooth b) (zero_lt_one.trans hb),?_,
    fun _ => fixed hb,fun x hx => fixed hb (by linarith),fun x hx => fixed hb (by linarith)⟩
  · rw [extended_target]
    exact smooth_radial (inverse_smooth hb) (by norm_num : (0:ℝ) < 1/2)
  · rw [exterior_target]
    exact smooth_radial (inverse_smooth hb) one_pos

end Curvature.Restart.RadialEnd
