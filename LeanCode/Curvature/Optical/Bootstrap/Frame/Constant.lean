import Curvature.Optical.Bootstrap.Frame.Rotation

/-!
# The constant cap extension

Enlarge the comparison index to control the density derivative and
the mixed frame bound in terms of K₀ alone. Keep the connection on
the given leaf unchanged. The time matrix vanishes on the auxiliary
interval, independently of any later evolution.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X)
open Sharp.Frame (Leaf frameLength)
open Sharp.PlaneSobolev (C C_pos half_range)
open Heat.Plane (Comparable)
open Sobolev (axis classicalGradient)
open ParallelFrame (triple_entry_le norm_two_le gamma_pair_bound norm_le_pair)

variable {K₀ η K : ℝ} (P : Comparable K₀)

def enlarge (h : K₀ ≤ K) : Comparable K where
  one_le := P.one_le.trans h
  g := P.g
  smooth := P.smooth
  symm := P.symm
  bounds x v := ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ P.pos h)
    (sq_nonneg _)).trans (P.bounds x v).1,
    (P.bounds x v).2.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))⟩

namespace Root

theorem density_gradient (x : X) :
    ‖classicalGradient P.ρ x‖ ≤ 24*K₀^2 * ‖classicalGradient P.matrix x‖ := by
  let b := ‖classicalGradient P.matrix x‖
  have hb : 0 ≤ b := norm_nonneg _
  have hp := P.pos
  have hh (i j k : Fin 2) : |fderiv ℝ P.matrix x (axis i) j k| ≤ b :=
    triple_entry_le (classicalGradient P.matrix x) i j k
  have hΓ (i j k : Fin 2) : |P.Γ k i j x| ≤ 6*K₀ * b := by
    refine (PiLp.norm_apply_le (Chart.christoffel P.g x (axis i) (axis j)) k).trans ?_
    exact (norm_le_pair P (by positivity : 0 ≤ 3*b)
      (fun l => gamma_pair_bound P x i j l hh)).trans_eq (by ring)
  refine (norm_two_le (by positivity : 0 ≤ (6*K₀ * b + 6*K₀ * b)*K₀)
    (F := classicalGradient P.ρ x) ?_).trans_eq (by dsimp only [b]; ring)
  intro i
  change ‖fderiv ℝ P.ρ x (axis i)‖ ≤ _
  rw [Real.norm_eq_abs,P.density_partial,Fin.sum_univ_two,abs_mul,abs_of_pos (P.density_pos _)]
  exact mul_le_mul ((abs_add_le _ _).trans (add_le_add (hΓ _ _ _) (hΓ _ _ _)))
    (P.density _).2 (P.density_pos _).le (by positivity)

def cost (K₀ : ℝ) := max K₀ (max (fourCost K₀) (24*K₀^2 * K₀))
theorem le_cost (K₀ : ℝ) : K₀ ≤ cost K₀ := le_max_left _ _

variable (hη : η ∈ Icc 0 1) (h : coordinate P ≤ ENNReal.ofReal (K₀*η))

include hη h in
theorem density : Sharp.Frame.densityBound (enlarge P (le_cost K₀)) := by
  have hp := P.pos
  have hg : eLpNorm (classicalGradient P.matrix) 2 volume ≤ ENNReal.ofReal (K₀*η) :=
    le_trans (le_trans (le_trans le_add_self le_self_add) le_self_add) h
  have hu : 24*K₀^2 * (K₀*η) ≤ cost K₀ :=
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp.le hη.2) (by positivity)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall (density_gradient P)) 2).trans
    ((mul_le_mul_right hg _).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 24*K₀^2)]
  exact ENNReal.ofReal_le_ofReal hu

def constant : Planar.Geometry (cost K₀) 1 where
  time := ⟨zero_lt_one,le_rfl⟩
  P _ := enlarge P (le_cost K₀)
  metric := P.smooth.comp_contDiffOn contDiffOn_snd
  B := 0
  connection := contDiffOn_const
  compatible _ _ x v w := by
    simp only [Pi.zero_apply,zero_apply,map_zero,add_zero]
    exact hasDerivWithinAt_const _ _ _
  e _ := frame P
  smooth i := (smooth P i).comp_contDiffOn contDiffOn_snd
  ortho _ _ := ortho P
  parallel z hz i := by
    apply (Tensor.vectorEquiv X).injective
    rw [ParallelFrame.dt_vector zero_lt_one hz.1 (0 : Planar.Base → X →L[ℝ] X)
        (u := fun y => frame P y.2 i) (hasDerivWithinAt_const z.1 (Icc 0 1) (frame P z.2 i)),
      map_zero,Pi.zero_apply,zero_apply,zero_add]
  bound := by
    have hc := C_pos half_range
    have hp := P.pos
    have hf : 0 ≤ fourCost K₀ := by unfold fourCost; positivity
    refine le_trans (b := eLpNorm (frameLength P (frame P)) 4 volume)
      (eLpNorm_mono_enorm fun x => ?_) (((frame_bound P h).2).trans
        (ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_right hf hη.2).trans
          ((le_max_left _ _).trans (le_max_right _ _)))))
    rw [enorm_eq_self]
    exact iSup₂_le fun _ _ => (Real.enorm_of_nonneg ((leaf P).length_nonneg x)).symm.le

theorem constant_density : (constant P hη h).Density := fun _ _ => density P hη h

end Root
end Curvature.Optical.Bootstrap
