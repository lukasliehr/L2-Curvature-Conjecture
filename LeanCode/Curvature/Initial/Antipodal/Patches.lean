import Curvature.Initial.Antipodal.Basic

/-!
# Windows cut out by coarse angular patches
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real InnerProductSpace
noncomputable section

namespace Curvature.Initial.Antipodal
open Angular (Sphere Space)
open ScalarAssembly
open Differentiate (unit unit_measurable)
open Bounds (D)

variable (P : Partitions)

theorem coarse_norm (s : Fin P.N) (f : D) : ‖(P.coarse s f).val‖ ≤ ‖f.val‖ :=
  (angular_mask (P.alpha.borel s) (P.alpha.range s)).norm_le f

theorem coarse_support (s : Fin P.N) (f : D) :
    AngleSupport (P.coarse s f) (cap (P.center s) P.ρ) := by
  filter_upwards [P.alpha.cut_ae s f,Measure.ae_ne volume (0:Space)] with ξ he hz hn
  have hw : P.alpha.weight s (unit ξ) = 0 := by
    by_contra hn'
    exact hn (P.alpha.support s (subset_tsupport _ hn'))
  rw [Partitions.coarse,he,angular,if_neg hz,hw,zero_smul]

theorem angular_change {e : Space} (he : ‖e‖ = 1) {s : Fin P.N} {w : Sphere}
    (hw : w ∈ cap (P.center s) P.ρ) :
    |⟪e,w.val⟫_ℝ - ⟪e,(P.center s).val⟫_ℝ| ≤ 1/16 := by
  have hd := mem_closedBall.mp hw
  rw [Subtype.dist_eq,dist_eq_norm] at hd
  rw [← inner_sub_right]
  refine (abs_real_inner_le_norm ..).trans ?_
  rw [he,one_mul]
  linarith [P.radius.2,P.threshold.2]

theorem projection {ξ : Space} (e : Space) :
    ⟪e,ξ⟫_ℝ = ‖ξ‖ * ⟪e,(unit ξ).val⟫_ℝ := by
  by_cases hz : ξ = 0
  · simp [hz]
  rw [Differentiate.unit_apply hz,real_inner_smul_right,
    mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hz)]

theorem opposite_direction {s t : Fin P.N} (ho : P.opposite s t) :
    ∃ e : Space, ‖e‖ = 1 ∧
      (∀ w ∈ cap (P.center s) P.ρ, 1/2 ≤ ⟪e,w.val⟫_ℝ) ∧
      (∀ w ∈ cap (P.center t) P.ρ, ⟪e,w.val⟫_ℝ ≤ -(1/2)) := by
  let c := (P.center s).val
  let d := (P.center t).val
  have hc : ‖c‖ = 1 := norm_eq_of_mem_sphere (P.center s)
  have hd : ‖d‖ = 1 := norm_eq_of_mem_sphere (P.center t)
  have hh : √2 < ‖c - d‖ := by
    have hh := P.opposite_center ho
    rw [Subtype.dist_eq,dist_eq_norm] at hh
    exact hh
  have hl : 9/8 ≤ ‖c - d‖ :=
    (Real.le_sqrt_of_sq_le (by norm_num : ((9:ℝ)/8)^2 ≤ 2)).trans hh.le
  let e := ‖c-d‖⁻¹ • (c-d)
  have he : ‖e‖ = 1 := by
    dsimp [e]
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (by linarith)]
  have hec : ⟪e,c⟫_ℝ = ‖c-d‖/2 := by
    have hp : 0 < ‖c-d‖ := by linarith
    dsimp [e]
    rw [real_inner_smul_left,← div_eq_inv_mul,div_eq_iff hp.ne',inner_sub_left,real_inner_self_eq_norm_sq,
      real_inner_comm c d,div_mul_eq_mul_div,← sq,norm_sub_sq_real,hc,hd]
    ring
  have hed : ⟪e,d⟫_ℝ = -(‖c-d‖/2) := by
    have hh' : ⟪e,c-d⟫_ℝ = ‖c-d‖ := by
      dsimp [e]
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ (by linarith)]
    rw [inner_sub_right] at hh'
    linarith
  refine ⟨e,he,fun w hw => ?_,fun w hw => ?_⟩
  · have hh' := (abs_le.mp (angular_change P he hw)).1
    change -(1/16:ℝ) ≤ ⟪e,w.val⟫_ℝ - ⟪e,c⟫_ℝ at hh'
    linarith
  have hh' := (abs_le.mp (angular_change P he hw)).2
  change ⟪e,w.val⟫_ℝ - ⟪e,d⟫_ℝ ≤ (1/16:ℝ) at hh'
  linarith

def patch (s : Fin P.N) (l : ℝ) {r : ℝ} (hr : 0 < r) : Window where
  E := (fun ξ : Space => ‖ξ‖) ⁻¹' Icc l r ∩ unit ⁻¹' cap (P.center s) P.ρ
  measurable := (measurable_norm measurableSet_Icc).inter
    (unit_measurable measurableSet_closedBall)
  R := r
  positive := hr
  bound := fun _ h => h.1.2

theorem patch_mem (s : Fin P.N) {l r : ℝ} (hr : 0 < r) {v : D}
    (hv : ∀ᵐ ξ ∂volume, ‖ξ‖ ∉ Icc l r → v.val ξ = 0) :
    (P.coarse s v).val ∈ (patch P s l hr).X := by
  change ∀ᵐ ξ ∂volume, ξ ∉ (patch P s l hr).E → (P.coarse s v).val ξ = 0
  filter_upwards [hv,coarse_support P s v,P.alpha.cut_ae s v] with ξ h₁ h₂ he hx
  by_cases hh : ‖ξ‖ ∈ Icc l r
  · exact h₂ (fun hz => hx ⟨hh,hz⟩)
  rw [Partitions.coarse,he,h₁ hh,smul_zero]

end Curvature.Initial.Antipodal
