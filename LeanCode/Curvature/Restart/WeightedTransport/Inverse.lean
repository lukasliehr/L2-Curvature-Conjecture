import Curvature.Restart.WeightedTransport.CurvatureEvolution
import Curvature.Restart.WeightedTransport.Entries

/-!
# Time derivatives of the inverse metric and the first label derivative

Both formulas are identities of actual derivatives within the
half-line at zero. The bounds depend only on the common slice data.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci grad hess gauge Q axis Bidegree)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Evolution
open Transport

variable {R Λ M b t : ℝ} {g k : ℝ → X → Mat} {n : ℝ → X → ℝ} {x : X}
    (h : Evolution R Λ M b g k n) (ht : t ∈ Ico 0 b) (hx : x ∈ exterior R)

include h ht hx

theorem has_dtg :
    HasDerivWithinAt (fun s => g s x) ((-2*n t x) • k t x) (Ici 0) t := by
  have hh := h.g_smooth.has_time ht hx
  have he : derivWithin (fun s => g s x) (Ici 0) t = (-2*n t x) • k t x := by
    ext i j
    have hu := (RicciCoordinates.coord i j).hasFDerivAt.comp_hasDerivWithinAt t hh
    exact (hu.derivWithin (uniqueDiffOn_Ici _ _ ht.1)).symm.trans (h.dtg t ht x hx i j)
  exact he ▸ hh

theorem has_dtInverse (i j : Idx) :
    HasDerivWithinAt (fun s => (g s x)⁻¹ i j)
      (2*n t x * ((g t x)⁻¹ * k t x * (g t x)⁻¹) i j) (Ici 0) t := by
  have hu := ((h.slice t ht).metric.positive x hx).isUnit
  have ha := (hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit).comp_hasDerivWithinAt t
    (h.has_dtg ht hx)
  have hb : HasDerivWithinAt (fun s => (g s x)⁻¹)
      ((2*n t x) • ((g t x)⁻¹ * k t x * (g t x)⁻¹)) (Ici 0) t := by
    simp_rw [Matrix.nonsing_inv_eq_ringInverse]
    rw [show Ring.inverse (g t x) = ↑(hu.unit⁻¹) from Ring.inverse_unit hu.unit]
    simpa only [Function.comp_def,neg_apply,ContinuousLinearMap.mulLeftRight_apply,
      Matrix.mul_smul,Matrix.smul_mul,neg_mul,mul_neg,neg_smul,neg_neg] using! ha
  exact (RicciCoordinates.coord i j).hasFDerivAt.comp_hasDerivWithinAt t hb

theorem dtInverse_bound (i j : Idx) :
    |2*n t x * ((g t x)⁻¹ * k t x * (g t x)⁻¹) i j| ≤ 2*Λ^2*M := by
  let z : Sample Λ M := ⟨R,g t,k t,n t,x,h.slice t ht,hx⟩
  have hs := h.slice t ht
  have hm := (elliptic_matrix_bounds (hs.metric.symmetric x hx) hs.metric.lower
    (hs.metric.bounds x hx)).2.2
  have hΛ := zero_le_one.trans hs.metric.lower
  have hn := hs.range x hx
  have he : |((g t x)⁻¹ * k t x * (g t x)⁻¹) i j| ≤ Λ * (Λ*M) :=
    (entry_le _ _ _).trans ((hm ((g t x)⁻¹ * k t x)).2.2.trans
      (mul_le_mul_of_nonneg_left ((hm (k t x)).2.1.trans
        (mul_le_mul_of_nonneg_left ((k_le z).trans ((U_le_W z).trans (W_le z))) hΛ)) hΛ))
  rw [abs_mul,abs_of_pos (mul_pos (by norm_num) hn.1),sq,mul_assoc 2 (Λ * Λ),mul_assoc Λ]
  exact mul_le_mul (mul_le_of_le_one_right (by norm_num) hn.2) he (abs_nonneg _) (by norm_num)

theorem has_dtDg (p i j : Idx) :
    HasDerivWithinAt (fun s => K (g s) p i j x)
      (-2*part p (n t) x * k t x i j + (-2*n t x) * K (k t) p i j x) (Ici 0) t := by
  have h₀ := (h.g_smooth.K p i j).has_time ht hx
  have hs := h.slice t ht
  have hh := ((Diff.of_smooth hs.n_smooth hx p).scale (-2)).mul
    (Diff.of_smooth (RicciCoordinates.coord_regular hs.k_smooth i j) hx p)
  have he := ((h.g_smooth.coord i j).comm ht hx p).trans
    ((part_congr hx (f := fun y => derivWithin (fun s => g s y i j) (Ici 0) t)
      (h := fun y => -2*n t y*k t y i j) (fun y hy => h.dtg t ht y hy i j) p).trans hh.2)
  exact he ▸ h₀

theorem dtDg_bound (p i j : Idx) :
    |derivWithin (fun s => K (g s) p i j x) (Ici 0) t| ≤
      2*M * (‖k t x‖ + ‖D 1 (k t) x‖) := by
  let z : Sample Λ M := ⟨R,g t,k t,n t,x,h.slice t ht,hx⟩
  have hs := h.slice t ht
  have hp : |part p (n t) x| ≤ M := (Real.norm_eq_abs _).symm.trans_le
    ((part_le (n t) x p).trans ((dn_le z).trans (W_le z)))
  have hn := hs.range x hx
  have hh : |K (k t) p i j x| ≤ ‖D 1 (k t) x‖ := by
    rw [K_apply hs.k_smooth hx]
    exact (entry_le _ _ _).trans (part_le _ _ _)
  rw [(h.has_dtDg ht hx p i j).derivWithin (uniqueDiffOn_Ici _ _ ht.1),mul_add]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_neg,abs_of_pos hn.1,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hm := zero_le_one.trans hs.one
  exact add_le_add (mul_le_mul (by gcongr) (entry_le _ _ _) (abs_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left (hn.2.trans hs.one) (by norm_num)) hh
      (abs_nonneg _) (by positivity))

end Evolution
end Curvature.Restart.Exterior
