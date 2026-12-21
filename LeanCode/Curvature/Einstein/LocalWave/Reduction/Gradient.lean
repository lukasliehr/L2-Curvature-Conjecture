import Curvature.Einstein.LocalWave.Reduction.Rows

/-!
# Propagation of the gradient data

For `st:einstein-b:local-linear`, on each vertical line the difference
between a spatial row and the corresponding derivative has zero time
derivative. Its value at time zero is fixed by the initial identity map.
-/

open Filter Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Einstein.LocalWave

open Sobolev (axis Domain)
open Frozen (State component)
open Wave (Point)

def cylinder (T R : ℝ) : Set (Point 3) := Ioo (-T) T ×ˢ ball 0 R
def domain (T R : ℝ) : Set X := spacetime '' cylinder T R

variable {V : X → State 4} {x : X} {t T R : ℝ} {y : Domain 3}

theorem cylinder_open (T R : ℝ) : IsOpen (cylinder T R) := isOpen_Ioo.prod isOpen_ball

theorem domain_open (T R : ℝ) : IsOpen (domain T R) :=
  spacetime.isOpenMap _ (cylinder_open T R)

theorem mem_domain (ht : t ∈ Ioo (-T) T) (hy : y ∈ ball 0 R) : point t y ∈ domain T R :=
  mem_image_of_mem spacetime (show (t,y) ∈ cylinder T R from ⟨ht,hy⟩)

private theorem time_line {f : X → X} (hd : DifferentiableAt ℝ f (point t y)) :
    HasDerivAt (fun s => f (point s y)) (Dₐ 0 f (point t y)) t := by
  have hh : HasDerivAt (fun s => point s y) (axis 0) t := by
    rw [← spacetime_time]
    exact spacetime.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
  exact hd.hasFDerivAt.comp_hasDerivAt t hh

private theorem initial_spatial (ht : 0 < T) (hs : ContDiffOn ℝ ∞ V (domain T R))
    (h₀ : ∀ z ∈ ball 0 R, V (point 0 z) = initial z)
    (hy : y ∈ ball 0 R) (j : Fin 3) :
    Dₐ j.succ (Z V) (point 0 y) = W V j.succ (point 0 y) := by
  have hx := mem_domain (show (0:ℝ) ∈ Ioo (-T) T from ⟨neg_neg_of_pos ht,ht⟩) hy
  let L : Domain 3 →L[ℝ] X := spacetime.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ _)
  have he : Z V ∘ L =ᶠ[𝓝 y] ⇑L := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    change component 0 (V (point 0 z)) = point 0 z
    rw [h₀ z hz,initial,Frozen.component_u]
  have hd : DifferentiableAt ℝ (Z V) (L y) :=
    (((component 0).contDiff.comp_contDiffOn hs).contDiffAt
      ((domain_open T R).mem_nhds hx)).differentiableAt (by simp)
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [(hd.hasFDerivAt.comp y L.hasFDerivAt).fderiv, ContinuousLinearMap.fderiv] at h
  have h' := DFunLike.congr_fun h (axis j)
  have ha : L (axis j) = axis j.succ := spacetime_space j
  rw [ContinuousLinearMap.comp_apply,ha] at h'
  rw [W,h₀ _ hy,initial,Frozen.component_w]
  exact h'

private theorem mixed_time (hs : ContDiffOn ℝ ∞ V (domain T R))
    (hv : ∀ x ∈ domain T R, Dₐ 0 (Z V) x = W V 0 x) (hx : x ∈ domain T R) (j : Fin 3) :
    Dₐ 0 (Dₐ j.succ (Z V)) x = Dₐ j.succ (W V 0) x := by
  have hz : ContDiffOn ℝ (2 : ℕ) (Z V) (domain T R) :=
    ((component 0).contDiff.comp_contDiffOn hs).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  have hh : Dₐ 0 (Dₐ j.succ (Z V)) x = Dₐ j.succ (Dₐ 0 (Z V)) x :=
    Sobolev.directional_perm (domain_open T R) hz (vs := [axis 0,axis j.succ])
      (by simp) (List.Perm.swap _ _ []) hx
  have he : Dₐ 0 (Z V) =ᶠ[𝓝 x] W V 0 := ((domain_open T R).eventually_mem hx).mono hv
  exact hh.trans (DFunLike.congr_fun he.fderiv_eq (axis j.succ))

theorem gradient_rows (ht : 0 < T) (hs : ContDiffOn ℝ ∞ V (domain T R))
    (h₀ : ∀ z ∈ ball 0 R, V (point 0 z) = initial z)
    (hv : ∀ x ∈ domain T R, Dₐ 0 (Z V) x = W V 0 x)
    (hw : ∀ x ∈ domain T R, ∀ j : Fin 3,
      Dₐ 0 (W V j.succ) x = Dₐ j.succ (W V 0) x) :
    ∀ x ∈ domain T R, ∀ k, Dₐ k (Z V) x = W V k x := by
  rintro _ ⟨⟨t,y⟩,⟨ht',hy⟩,rfl⟩ k
  change Dₐ k (Z V) (point t y) = W V k (point t y)
  cases k using Fin.cases with
  | zero => exact hv _ (mem_domain ht' hy)
  | succ j =>
    let F (s : ℝ) := Dₐ j.succ (Z V) (point s y) - W V j.succ (point s y)
    have hz : ContDiffOn ℝ ∞ (Z V) (domain T R) := (component 0).contDiff.comp_contDiffOn hs
    have hz' : ContDiffOn ℝ ∞ (Dₐ j.succ (Z V)) (domain T R) :=
      (hz.fderiv_of_isOpen (domain_open T R) (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const
    have hw' : ContDiffOn ℝ ∞ (W V j.succ) (domain T R) :=
      (component j.succ.succ).contDiff.comp_contDiffOn hs
    have hd (s) (hs' : s ∈ Ioo (-T) T) : HasDerivWithinAt F 0 (Ioo (-T) T) s := by
      have hx := mem_domain hs' hy
      have hn := (domain_open T R).mem_nhds hx
      have h := (time_line ((hz'.contDiffAt hn).differentiableAt (by simp))).sub
        (time_line ((hw'.contDiffAt hn).differentiableAt (by simp)))
      rw [mixed_time hs hv hx j,hw _ hx j,sub_self] at h
      exact h.hasDerivWithinAt
    have he := (convex_Ioo (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ => (0 : X)) hd (fun _ _ => norm_zero.le)
      (show (0 : ℝ) ∈ Ioo (-T) T from ⟨neg_neg_of_pos ht,ht⟩) ht'
    have hzero : F 0 = 0 := sub_eq_zero.mpr (initial_spatial ht hs h₀ hy j)
    rw [hzero,sub_zero,zero_mul] at he
    exact sub_eq_zero.mp (norm_le_zero_iff.mp he)

end Curvature.Einstein.LocalWave
