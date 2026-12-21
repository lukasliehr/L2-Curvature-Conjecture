import Curvature.Harmonic.InteriorHessian
import Curvature.Harmonic.Chart
import Curvature.Weighted.Basic

/-!
# Compact exterior cutoffs with uniform derivative bounds

In step 3 of `st:a3-harmonic-order:coordinates`, the inner and outer
transition annuli are disjoint. Near any point the product therefore
reduces to a single radial cutoff or its complement.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart

open RicciCoordinates (Mat part)
open Sobolev Extension.Ball.Density
open Weighted (exterior vol)

variable {r N B D : ℝ} {θ W F : X → ℝ} {a : X → Mat 3}

open RadialCutoff (η c₀)
open Extension.Ball.Density.Radial (radius)

def cutoffConstant := c₀

theorem cutoffConstant_ge : 1 ≤ cutoffConstant := RadialCutoff.c₀_ge

structure Cutoff (r : ℝ) (θ : X → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ θ
  compact : HasCompactSupport θ
  support : tsupport θ ⊆ exterior (r+1)
  range : ∀ x, θ x ∈ Icc (0:ℝ) 1
  first : ∀ x i, |part i θ x| ≤ cutoffConstant
  second : ∀ x i j, |part i (part j θ) x| ≤ cutoffConstant

def cutoff (r N : ℝ) (x : X) := (1 - η 0 (r+1) (r+2) x) * η 0 N (2*N) x

private theorem radius_zero (x : X) : Radial.radius 0 x = ‖x‖ := by simp [Radial.radius]

private theorem radial_part {s t : ℝ} (hs : 0 < s) (ht : 1 ≤ t-s) (x : X) :
    (∀ i, |part i (η 0 s t) x| ≤ c₀) ∧
    ∀ i j, |part i (part j (η 0 s t)) x| ≤ c₀ := by
  have hst : s < t := by linarith
  obtain ⟨h₁,h₂⟩ := RadialCutoff.jet_bounds (le_refl 3) hs hst 0 x
  have hh := inv_le_one_of_one_le₀ ht
  have hpos := zero_le_one.trans cutoffConstant_ge
  have hp : 0 ≤ c₀ := hpos
  refine ⟨fun i => ?_,fun i j => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (D₁ (η 0 s t) x) i).trans
      (h₁.trans (mul_le_of_le_one_right hp hh))
  · rw [← Real.norm_eq_abs]
    have he : part i (part j (η 0 s t)) x = D₂ (η 0 s t) x i j :=
      H_apply (RadialCutoff.smooth 0 hs hst).contDiffAt (axis i) (axis j)
    rw [he]
    exact (PiLp.norm_apply_le _ _).trans ((PiLp.norm_apply_le _ _).trans
      (h₂.trans (mul_le_of_le_one_right hp (pow_le_one₀ (inv_nonneg.mpr (by linarith)) hh))))

private theorem germ_part {x : X} {u v : X → ℝ} (he : u =ᶠ[𝓝 x] v) (i : Fin 3) :
    part i u =ᶠ[𝓝 x] part i v :=
  (he.fderiv (𝕜 := ℝ)).mono fun _ h => DFunLike.congr_fun h _

private theorem cutoff_part (hr : 0 < r) (hn : r+2 < N) (x : X) :
    (∀ i, |part i (cutoff r N) x| ≤ c₀) ∧
    ∀ i j, |part i (part j (cutoff r N)) x| ≤ c₀ := by
  by_cases hx : ‖x‖ ≤ r+2
  · have hh := RadialCutoff.inner_plateau (show N < 2*N by linarith)
      (x := x) (c := 0) (by rw [radius_zero]; linarith)
    let f := η (0 : X) (r+1) (r+2)
    have he : cutoff r N =ᶠ[𝓝 x] fun y => 1 - f y := by
      filter_upwards [hh] with y hy
      rw [cutoff,hy,mul_one]
    have hv (i : Fin 3) : part i (fun y => 1 - f y) = -part i f := by
      funext y
      rw [part,fderiv_const_sub]
      rfl
    have hu := radial_part (t := r+2) (show 0 < r+1 by linarith) (by linarith) x
    constructor
    · intro i
      rw [(germ_part he i).eq_of_nhds,hv,Pi.neg_apply,abs_neg]
      exact hu.1 i
    · intro i j
      rw [(germ_part (germ_part he j) i).eq_of_nhds,hv,part,fderiv_neg,neg_apply,abs_neg]
      exact hu.2 i j
  · have hh := RadialCutoff.outer_plateau (show r+1 < r+2 by linarith)
      (x := x) (c := 0) (by rw [radius_zero]; linarith)
    have he : cutoff r N =ᶠ[𝓝 x] η 0 N (2*N) := by
      filter_upwards [hh] with y hy
      rw [cutoff,hy,sub_zero,one_mul]
    have hu := radial_part (t := 2*N) (show 0 < N by linarith) (by linarith) x
    exact ⟨fun i => by rw [(germ_part he i).eq_of_nhds]; exact hu.1 i,
      fun i j => by rw [(germ_part (germ_part he j) i).eq_of_nhds]; exact hu.2 i j⟩

theorem cutoff_spec (hr : 0 < r) (hn : r+2 < N) : Cutoff r (cutoff r N) := by
  have hm := radial_cutoff (Or.inr rfl) (0:X) (show 0 < r+1 by linarith)
    (show r+1 < r+2 by linarith)
  have ho := radial_cutoff (Or.inr rfl) (0:X) (show 0 < N by linarith)
    (show N < 2*N by linarith)
  refine ⟨(contDiff_const.sub hm.1).mul ho.1,ho.2.1.mul_left,?_,?_,
    fun x => (cutoff_part hr hn x).1,fun x => (cutoff_part hr hn x).2⟩
  · intro x hx
    by_contra he
    have hh := RadialCutoff.inner_plateau (show r+1 < r+2 by linarith)
      (x := x) (c := 0) (by change ¬r+1 < ‖x‖ at he; rw [radius_zero]; linarith)
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [hh] with y hy
    simp [cutoff,hy]
  · intro x
    have hi := hm.2.2.2.1 x
    have he := ho.2.2.2.1 x
    exact ⟨mul_nonneg (sub_nonneg.mpr hi.2) he.1,
      (mul_le_of_le_one_left he.1 (sub_le_self _ hi.1)).trans he.2⟩

theorem exists_cutoffs (hr : 0 < r) :
    ∃ θ : ℕ → X → ℝ, (∀ n, Cutoff r (θ n)) ∧
      ∀ x ∈ (exterior (r+2) : Set X), ∀ᶠ n in atTop, θ n x = 1 := by
  let R (n : ℕ) := r+3+n
  have hR (n : ℕ) : r+2 < R n := by unfold R; linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨fun n => cutoff r (R n),fun n => cutoff_spec hr (hR n),?_⟩
  intro x hx
  change r+2 < ‖x‖ at hx
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖x‖)] with n hn
  change (1 - η 0 (r+1) (r+2) x) * η 0 (R n) (2*R n) x = 1
  rw [RadialCutoff.outer_zero (show r+1 < r+2 by linarith)
    (by rw [radius_zero]; linarith),RadialCutoff.inner_one (show R n < 2*R n by
      unfold R; linarith) (by rw [radius_zero]; unfold R; linarith)]
  norm_num

end Curvature.Harmonic.ExteriorChart
