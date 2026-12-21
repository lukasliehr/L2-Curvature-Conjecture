import Curvature.Parabolic.Coefficients.Slice
import Curvature.Parabolic.Coefficients.Time
import Curvature.Sobolev.Gradient

/-!
# Sharp jet variation from the six-coordinate seminorm

The three columns correspond to three different first-order
terms in the joint sum. Counting them together avoids a dimension
factor in the contraction estimate.
-/

open Filter Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Coefficients
open Composition (X Z)
open Sobolev (directional axis MultiIndex indices)

private def unitJet (i : Fin 3) : MultiIndex 3 := Pi.single i 1

private theorem unitJet_injective : Function.Injective unitJet := by
  intro i j h
  by_contra hn
  have he := congrFun h i
  simp [unitJet,hn] at he

private theorem unitJet_axes (i : Fin 3) : axes 0 0 (unitJet i) = [(0,0,axis i)] := by
  simp [axes,Composition.axes,unitJet,
    List.perm_singleton.mp (Sobolev.single_coordinate_perm i).symm]

variable {a : Domain → Mat} {b : Domain → ℝ} {y₀ : X} {r σ t : ℝ} {z z' : Z}

theorem jet_columns (a : Domain → Mat) (b : Domain → ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) (y : X) (hz : ‖z‖ ≤ σ) :
    (∑ i : Fin 3, ‖fderiv ℝ a (t,y,z) (0,0,axis i)‖ₑ) ≤ Γ a b σ := by
  unfold Γ
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (show 0 ∈ Finset.range 6 by decide))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
    (show (0:MultiIndex 2) ∈ indices 2 (5-0) by simp))
  have hs : Finset.univ.image unitJet ⊆ indices 3 (5-0-∑ i, (0:MultiIndex 2) i) := by
    intro m hm
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
    simp [unitJet,Sobolev.mem_indices]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => zero_le))
  rw [Finset.sum_image unitJet_injective.injOn]
  refine Finset.sum_le_sum fun i _ => le_iSup₂_of_le t ht <|
    le_iSup_of_le y <| le_iSup₂_of_le z hz ?_
  rw [unitJet_axes]
  exact le_add_right le_rfl

theorem Data.jet_difference (h : Data a b y₀ r) (ht : t ∈ Icc (0:ℝ) 1)
    (y : X) (hz : ‖z‖ ≤ σ) (hz' : ‖z'‖ ≤ σ) :
    ‖a (t,y,z) - a (t,y,z')‖ ≤ (Γ a b σ).toReal * ‖z-z'‖ := by
  let f := fun u : Z => a (t,y,u)
  have he (u : Z) := (h.smooth_a.differentiable (by simp) (t,y,u)).hasFDerivAt.comp u
    ((hasFDerivAt_const (𝕜 := ℝ) t u).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) y u).prodMk (hasFDerivAt_id u)))
  refine (convex_closedBall (0:Z) σ).norm_image_sub_le_of_norm_fderiv_le (f := f)
    (fun u _ => (he u).differentiableAt) ?_ (mem_closedBall_zero_iff.mpr hz')
      (mem_closedBall_zero_iff.mpr hz)
  intro u hu
  apply ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg
  intro v
  have hh : ∑ i : Fin 3, ‖fderiv ℝ f u (axis i)‖ ≤ (Γ a b σ).toReal := by
    have hh := ENNReal.toReal_mono (h.gamma_lt_top σ).ne (jet_columns a b ht y
      (mem_closedBall_zero_iff.mp hu))
    rw [ENNReal.toReal_sum (fun _ _ => enorm_ne_top)] at hh
    simp only [toReal_enorm] at hh
    exact le_trans (le_of_eq <| Finset.sum_congr rfl fun i _ =>
      congrArg norm (DFunLike.congr_fun (he u).fderiv (axis i))) hh
  calc
    ‖fderiv ℝ f u v‖ = ‖∑ i, v i • fderiv ℝ f u (axis i)‖ := by
      have hh' := congrArg (fderiv ℝ f u) (Sobolev.sum_coord_axis v)
      simp only [map_sum,map_smul] at hh'
      exact congrArg norm hh'.symm
    _ ≤ (∑ i : Fin 3, ‖fderiv ℝ f u (axis i)‖) * ‖v‖ := by
      rw [Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [norm_smul,mul_comm]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (norm_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)

end Curvature.Parabolic.Coefficients
