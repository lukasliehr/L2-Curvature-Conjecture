import Curvature.Initial.ScalarPackets.Support

/-!
# Separation for coarse and fine angular patches

Lemma `st:scalar-assembly:counting` (iii) and the opposite-patch
assertion of (v).
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ScalarAssembly.Partitions
open Angular (Sphere Space)
open Bounds (D)

variable (P : Partitions)

theorem nonopposite_inner {s t : Fin P.N} (ho : ¬ P.opposite s t) {w z : Sphere}
    (hw : w ∈ tsupport (P.alpha.weight s)) (hz : z ∈ tsupport (P.alpha.weight t)) :
    -1 + P.τ / 2 ≤ ⟪w.val,z.val⟫ := by
  have hw' := mem_closedBall.mp (P.alpha.support s hw)
  have hz' := mem_closedBall.mp (P.alpha.support t hz)
  rw [Subtype.dist_eq,dist_eq_norm] at hw' hz'
  have ha := abs_le.mp (abs_real_inner_le_norm (w.val - (P.center s).val) z.val)
  have hb := abs_le.mp (abs_real_inner_le_norm (P.center s).val (z.val - (P.center t).val))
  rw [inner_sub_left,norm_eq_of_mem_sphere,mul_one] at ha
  rw [inner_sub_right,norm_eq_of_mem_sphere,one_mul] at hb
  unfold opposite at ho
  linarith [P.radius.2,P.threshold.1]

theorem opposite_center {s t : Fin P.N} (ho : P.opposite s t) :
    √2 < dist (P.center s) (P.center t) := by
  rw [Subtype.dist_eq,dist_eq_norm]
  apply (Real.sqrt_lt (by norm_num) (norm_nonneg _)).mpr
  rw [norm_sub_sq_real,norm_eq_of_mem_sphere,norm_eq_of_mem_sphere]
  unfold opposite at ho
  linarith [P.threshold.2]

theorem center_close (h : Width) {i : P.Label h} {f : D} (hi : P.piece h i f ≠ 0) :
    dist (P.center i.1) i.2.val ≤ P.ρ + P.C * h.val := by
  obtain ⟨w,hw,hv⟩ := (P.piece_support h i f).nonempty hi
  exact (dist_triangle_left _ _ w).trans (add_le_add
    (mem_closedBall.mp (P.alpha.support i.1 hw)) (mem_closedBall.mp hv))

theorem cutoff_width {Λ : ℝ} (hΛ : 1 ≤ Λ) {L : ℕ} (hcut : P.cutoff L ≤ Λ) :
    ((L:ℝ) + 2 * P.C) * (width hΛ).val ≤ 1 / 4 := by
  have hp := zero_lt_one.trans_le hΛ
  change _ * Λ ^ (-(1/2:ℝ)) ≤ _
  rw [Real.rpow_neg hp.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have he : 4 * ((L:ℝ) + 2 * P.C) ≤ √Λ :=
    Real.le_sqrt_of_sq_le ((by unfold cutoff; exact le_of_eq (by ring) :
      (4 * ((L:ℝ) + 2 * P.C))^2 ≤ P.cutoff L).trans hcut)
  linarith

theorem opposite_separated {Λ : ℝ} (hΛ : 1 ≤ Λ) {L : ℕ} (hcut : P.cutoff L ≤ Λ)
    {i j : P.Label (width hΛ)} (ho : P.opposite i.1 j.1) {f : D}
    (hi : P.piece (width hΛ) i f ≠ 0) (hj : P.piece (width hΛ) j f ≠ 0) :
    (L:ℝ) * (width hΛ).val < P.separation (width hΛ) i j := by
  have h1 := P.center_close _ hi
  have h2 := P.center_close _ hj
  have hr : (1:ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  unfold separation
  linarith [P.cutoff_width hΛ hcut,P.opposite_center ho,P.radius.2,P.threshold.2,
    dist_triangle_right (P.center i.1) (P.center j.1) j.2.val,
    dist_triangle (P.center i.1) i.2.val j.2.val]

end Curvature.Initial.ScalarAssembly.Partitions
