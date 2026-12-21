import Curvature.Wave.Equation

/-!
# Projection error in the Euclidean evolution

For `st:a3-linear-wave:euclidean`, view the projected equation as
the original equation with an extra source. The projection after L
costs one derivative at order m and the projection before L costs one
at order m+1. Neither projection is commuted across a coefficient.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Wave

variable {d q : ℕ} {S : System d q} {T lam Λ : ℝ} {m N : ℕ}

/-- The tail inequality with natural-number adjacent orders. -/
theorem project_tail_nat (hN : 1 ≤ N) {u : H d q m} {v : H d q ↑(m+1 : ℕ)}
    (he : lower (by simp : (m:ℝ) ≤ ↑(m+1 : ℕ)) v = u) :
    ‖u - project N m u‖ ≤ (N:ℝ)⁻¹ * ‖v‖ := by
  subst u
  have H (s : ℝ) (hs : s = (m:ℝ)+1) (hr : (m:ℝ) ≤ s) (w : H d q s) :
      ‖lower hr w - project N m (lower hr w)‖ ≤ (N:ℝ)⁻¹ * ‖w‖ := by
    subst s
    exact project_tail hN w
  exact H _ (by simp) (by simp) v

namespace System.Bounded

variable (h : S.Bounded T lam Λ) {t : ℝ}

def residual (N m : ℕ) (t : ℝ) (u : H d q ↑(m+1 : ℕ)) : H d q m :=
  let v := project N ↑(m+1 : ℕ) u
  h.principal m t v - project N m (h.principal m t v) + h.principal m t (u-v)

theorem residual_eq (N m : ℕ) (t : ℝ) (u : H d q ↑(m+1 : ℕ)) :
    h.residual N m t u =
      h.principal m t u - project N m (h.principal m t (project N ↑(m+1 : ℕ) u)) := by
  rw [residual]
  rw [map_sub]
  abel

theorem residual_continuous (N : ℕ) {u : ℝ → H d q ↑(m+1 : ℕ)}
    (hL : ContinuousOn (h.principal m) (Icc 0 T)) (hu : ContinuousOn u (Icc 0 T)) :
    ContinuousOn (fun t => h.residual N m t (u t)) (Icc 0 T) := by
  simp only [h.residual_eq]
  exact (hL.clm_apply hu).sub ((project N m).continuous.comp_continuousOn
    (hL.clm_apply ((project N ↑(m+1 : ℕ)).continuous.comp_continuousOn hu)))

theorem solves_residual {u : H d q ↑(m+1 : ℕ)} {v f : H d q m}
    (hs : h.solves (some N) m t u v f) :
    h.solves none m t u v (f + h.residual N m t u) := by
  change _ + project N m (h.principal m t (project N ↑(m+1 : ℕ) u)) = f at hs
  rw [h.unprojected,h.residual_eq,← hs]
  abel

theorem solves_sub {u u' : H d q ↑(m+1 : ℕ)} {v v' f a b : H d q m}
    (hs : h.solves none m t u v (f+a)) (hs' : h.solves none m t u' v' (f+b)) :
    h.solves none m t (u-u') (v-v') (a-b) := by
  rw [h.unprojected] at hs hs' ⊢
  rw [map_sub,map_sub,sub_add_sub_comm,hs,hs',add_sub_add_left_eq_sub]

theorem residual_bound (hN : 1 ≤ N) {C C' : ℝ} (hC : ‖h.principal m t‖ ≤ C)
    (hC' : ‖h.principal (m+1) t‖ ≤ C')
    (hc : ∀ w : H d q ↑(m+2 : ℕ),
      lower (by simp : (m:ℝ) ≤ ↑(m+1 : ℕ)) (h.principal (m+1) t w) =
        h.principal m t (lower (by simp : ↑(m+1:ℕ) ≤ (↑(m+2:ℕ) : ℝ)) w))
    {u : H d q ↑(m+1 : ℕ)} {w : H d q ↑(m+2 : ℕ)}
    (he : lower (by simp : ↑(m+1:ℕ) ≤ (↑(m+2:ℕ) : ℝ)) w = u) :
    ‖h.residual N m t u‖ ≤ (N:ℝ)⁻¹ * (C' + C) * ‖w‖ := by
  have hn := inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N)
  have hc' : 0 ≤ C' := (norm_nonneg (h.principal (m+1) t)).trans hC'
  have hv := project_tail_nat hN he
  have hp := hc (project N ↑(m+2:ℕ) w)
  rw [lower_project,he] at hp
  have h₁ := (project_tail_nat hN hp).trans (mul_le_mul_of_nonneg_left
    (((h.principal (m+1) t).le_of_opNorm_le hC' _).trans
      (mul_le_mul_of_nonneg_left (project_norm N w) hc')) hn)
  have h₂ := ((h.principal m t).le_of_opNorm_le hC _).trans
    (mul_le_mul_of_nonneg_left hv ((norm_nonneg (h.principal m t)).trans hC))
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end System.Bounded
end Curvature.Wave
