import Curvature.FIO.Branch.Mixed

/-!
# Interchanging the spatial and frequency orders

Lemma 26.3 (`st:fio-b:regularization`). A spatial jet of a frequency
derivative and the frequency derivative of a spatial jet evaluate
to the same map with the blocks of arguments exchanged. The flip is
isometric, so this interchange preserves the full derivative bound.
-/

open Filter Metric Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.FIO.Branch

set_option maxHeartbeats 350000
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def flipJet (j : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (X →L[ℝ] (X [×j]→L[ℝ] E)) ≃ₗᵢ[ℝ] (X [×j]→L[ℝ] (X →L[ℝ] E)) where
  toLinearEquiv := ContinuousLinearMap.flipMultilinearEquivₗ ℝ (fun _ : Fin j => X) X E
  norm_map' f := by
    change ‖f.flipMultilinear‖ = ‖f‖
    apply le_antisymm
    · apply MultilinearMap.mkContinuous_norm_le
      positivity
    · change ‖f.flipMultilinear.flipLinear‖ ≤ ‖f.flipMultilinear‖
      apply MultilinearMap.mkContinuousLinear_norm_le
      positivity

private theorem jets_succ (j : ℕ) (f : X → X → E) (x : X) :
    jets (j+1) f x = (continuousMultilinearCurryRightEquiv' ℝ j X E).symm ∘
      jets j (fun y η => fderiv ℝ (fun z => f z η) y) x := by
  funext η
  exact iteratedFDeriv_succ_eq_comp_right

theorem commute_jet (j : ℕ) {f : X → X → E}
    (hf : ContDiffOn ℝ ∞ (fun z : X × X => f z.1 z.2) Ω)
    (x : X) {ξ : X} (hξ : ξ ≠ 0) (m : Fin j → X) (v : X) :
    jets j (fun y η => fderiv ℝ (f y) η) x ξ m v = fderiv ℝ (jets j f x) ξ v m := by
  induction j generalizing E with
  | zero =>
    have he : jets 0 f x = (continuousMultilinearCurryFin0 ℝ X E).symm ∘ f x := rfl
    rw [he,LinearIsometryEquiv.comp_fderiv]
    rfl
  | succ j ih =>
    let g := fun y η => fderiv ℝ (fun z => f z η) y
    let A := (ContinuousLinearMap.flipₗᵢ ℝ X X E).toContinuousLinearEquiv
    have he : fderiv ℝ (fun y => fderiv ℝ (f y) ξ) =
        A ∘ (fun y => fderiv ℝ (g y) ξ) := funext fun y => commute (f := f) hf y hξ
    rw [jets_succ j f x,(continuousMultilinearCurryRightEquiv' ℝ j X E).symm.comp_fderiv
      (f := jets j g x) (x := ξ)]
    change iteratedFDeriv ℝ (j+1) (fun y => fderiv ℝ (f y) ξ) x m v = _
    have ha := ContinuousLinearEquiv.iteratedFDeriv_comp_left (𝕜 := ℝ) (E := X)
      (F := X →L[ℝ] X →L[ℝ] E) (G := X →L[ℝ] X →L[ℝ] E)
      (f := fun y => fderiv ℝ (g y) ξ) (x := x) (i := j) A
    rw [iteratedFDeriv_succ_apply_right,he,ha]
    exact DFunLike.congr_fun (ih (f := g) (spatial_smooth hf) (Fin.init m)) (m (Fin.last j))

theorem commute_frequency (j k : ℕ) {f : X → X → E}
    (hf : ContDiffOn ℝ ∞ (fun z : X × X => f z.1 z.2) Ω)
    (x : X) {ξ : X} (hξ : ξ ≠ 0) :
    ‖iteratedFDeriv ℝ k (jets j (fun y η => fderiv ℝ (f y) η) x) ξ‖ =
      ‖iteratedFDeriv ℝ (k+1) (jets j f x) ξ‖ := by
  have he : jets j (fun y η => fderiv ℝ (f y) η) x =ᶠ[𝓝 ξ]
      (flipJet j E) ∘ fderiv ℝ (jets j f x) := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
      (show ξ ∈ ({0}ᶜ : Set X) from hξ)] with η hη
    ext m v
    exact commute_jet j (f := f) hf x hη m v
  rw [(he.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
  have hh := LinearIsometryEquiv.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := X)
    (F := X →L[ℝ] (X [×j]→L[ℝ] E)) (G := X [×j]→L[ℝ] (X →L[ℝ] E))
    (flipJet j E) (fderiv ℝ (jets j f x)) ξ k
  exact hh.trans (norm_iteratedFDeriv_fderiv (n := k) (f := jets j f x) (x := ξ) (𝕜 := ℝ))

theorem commute_orders (j k : ℕ) {f : X → X → E}
    (hf : ContDiffOn ℝ ∞ (fun z : X × X => f z.1 z.2) Ω)
    (x : X) {ξ : X} (hξ : ξ ≠ 0) :
    ‖iteratedFDeriv ℝ j (fun y => iteratedFDeriv ℝ k (f y) ξ) x‖ =
      ‖iteratedFDeriv ℝ k (jets j f x) ξ‖ := by
  induction k generalizing E with
  | zero =>
    have he : (fun y => iteratedFDeriv ℝ 0 (f y) ξ) =
        (continuousMultilinearCurryFin0 ℝ X E).symm ∘ (fun y => f y ξ) := rfl
    rw [he,LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,norm_iteratedFDeriv_zero]
    rfl
  | succ k ih =>
    have he : (fun y => iteratedFDeriv ℝ (k+1) (f y) ξ) =
        (continuousMultilinearCurryRightEquiv' ℝ k X E).symm ∘
          (fun y => iteratedFDeriv ℝ k (fderiv ℝ (f y)) ξ) :=
      funext fun _ => iteratedFDeriv_succ_eq_comp_right
    rw [he]
    rw [(continuousMultilinearCurryRightEquiv' ℝ k X E).symm.norm_iteratedFDeriv_comp_left
      (fun y => iteratedFDeriv ℝ k (fderiv ℝ (f y)) ξ) x j]
    exact (ih (f := fun y => fderiv ℝ (f y)) (frequency_smooth hf)).trans
      (commute_frequency j k (f := f) hf x hξ)

end Curvature.FIO.Branch
