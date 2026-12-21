import Curvature.Einstein.CanonicalSlab.Propagation.StrictRegion
import Curvature.Einstein.ConeSpeed
import Curvature.Einstein.CanonicalRegions
import Curvature.Weighted.Spaces

/-!
# The wave domain with the attained null speed

Item (3) of `st:wave-atlas:notation`. The compact set uses the
Euclidean operator norm. The strict domain uses extended distance,
including when the complement is empty. On balls and exteriors its
sections have the exact radius change given by the wave speed.
-/

open Filter MeasureTheory Metric Module Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas

open Einstein (canonical canonicalSet point spacePart Sym SpatialVector)
open Einstein.CanonicalSlab (strictRegion)
open Weighted (exterior X)

variable {Λ : ℝ} (hΛ : 1 ≤ Λ)

abbrev coefficients (Λ : ℝ) := canonicalSet Λ

def outer := canonical (show 1 ≤ 2*Λ from by linarith [hΛ])

theorem outer_set : (outer hΛ).carrier = coefficients (2*Λ) := rfl

theorem outer_bounds {z : Sym 4} (hz : z ∈ (outer hΛ).carrier) :
    IsUnit z.val ∧ ‖z.val‖ ≤ 2*Λ ∧ ‖z.val⁻¹‖ ≤ 2*Λ ∧
    (2*Λ)⁻¹ ≤ -z.val⁻¹ 0 0 ∧
    ∀ v : X, (2*Λ)⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ Einstein.spatial z.val⁻¹ *ᵥ v.ofLp :=
  ⟨hz.1,hz.2.1,hz.2.2.1,le_neg.mpr hz.2.2.2.1,hz.2.2.2.2⟩

theorem outer_compact : (outer hΛ).carrier.Nonempty ∧ IsCompact (outer hΛ).carrier :=
  ⟨(outer hΛ).nonempty,(outer hΛ).compact⟩

def speed (hΛ : 1 ≤ Λ) := max 1 (outer hΛ).coneSpeed

theorem speed_ge : 1 ≤ speed hΛ := le_max_left ..

theorem speed_pos : 0 < speed hΛ := zero_lt_one.trans_le (speed_ge hΛ)

theorem speed_attained :
    ∃ z ∈ (outer hΛ).carrier, ∃ v : X, Einstein.ConeSpeed.velocityForm z v = 0 ∧
      ‖v‖ = (outer hΛ).coneSpeed := (outer hΛ).coneSpeed_spec.2.1

theorem causal_speed {z : Sym 4} (hz : z ∈ (outer hΛ).carrier) {v : X}
    (hv : Einstein.ConeSpeed.velocityForm z v ≤ 0) : ‖v‖ ≤ speed hΛ :=
  ((outer hΛ).coneSpeed_spec.2.2 z hz v hv).trans (le_max_right ..)

abbrev domain (hΛ : 1 ≤ Λ) (T : ℝ) (Ω : Set X) := strictRegion T (speed hΛ) Ω

theorem domain_open (T : ℝ) (Ω : Set X) : IsOpen (domain hΛ T Ω) :=
  Einstein.CanonicalSlab.strictRegion_open ..

theorem domain_univ (T : ℝ) :
    domain hΛ T univ = Einstein.Iteration.openSlab T :=
  Einstein.CanonicalSlab.strictRegion_univ ..

theorem domain_point (T t : ℝ) (Ω : Set X) (x : X) :
    point t x ∈ domain hΛ T Ω ↔
      |t| < T ∧ x ∈ Ω ∧ ENNReal.ofReal (speed hΛ * |t|) < infEDist x Ωᶜ := by
  rw [domain,Einstein.CanonicalSlab.strictRegion_point]
  refine and_congr_right fun _ => (and_iff_right_of_imp ?_).symm
  intro he
  by_contra hx
  rw [infEDist_zero_of_mem (show x ∈ Ωᶜ from hx)] at he
  exact he.not_ge zero_le

private theorem radial (x : X) (R : ℝ) (hr : 0 ≤ R) :
    ∃ y : X, ‖y‖ = R ∧ dist x y = |‖x‖ - R| := by
  by_cases hx : x = 0
  · subst x
    refine ⟨R • Sobolev.axis (0 : Fin 3),?_⟩
    simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
  have hp := norm_pos_iff.mpr hx
  refine ⟨(R / ‖x‖) • x,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne']
  · have hh : x - (R / ‖x‖) • x = (1 - R / ‖x‖) • x := by rw [sub_smul,one_smul]
    rw [dist_eq_norm,hh,norm_smul,Real.norm_eq_abs]
    conv_lhs => rhs; rw [← abs_of_pos hp]
    rw [← abs_mul,sub_mul,one_mul,div_mul_cancel₀ _ hp.ne']

theorem exterior_distance (x : X) {R : ℝ} (hr : 0 ≤ R) :
    infEDist x (exterior R : Set X)ᶜ = ENNReal.ofReal (‖x‖ - R) := by
  refine le_antisymm ?_ (le_infEDist.mpr ?_)
  · by_cases hx : R < ‖x‖
    · obtain ⟨y,hy,hd⟩ := radial x R hr
      have hm : y ∈ (exterior R : Set X)ᶜ := not_lt.mpr hy.le
      exact (infEDist_le_edist_of_mem hm).trans_eq
        (by rw [edist_dist,hd,abs_of_nonneg (sub_nonneg.mpr hx.le)])
    · rw [infEDist_zero_of_mem (show x ∈ (exterior R : Set X)ᶜ from hx)]
      exact zero_le
  · intro y hy
    have hm : ‖y‖ ≤ R := le_of_not_gt hy
    rw [edist_dist,dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal ((sub_le_sub_left hm _).trans (norm_sub_norm_le _ _))

theorem ball_distance (x : X) {R : ℝ} (hr : 0 ≤ R) :
    infEDist x (ball (0:X) R)ᶜ = ENNReal.ofReal (R - ‖x‖) := by
  refine le_antisymm ?_ (le_infEDist.mpr ?_)
  · by_cases hx : ‖x‖ < R
    · obtain ⟨y,hy,hd⟩ := radial x R hr
      have hm : y ∈ (ball (0:X) R)ᶜ := fun h => (mem_ball_zero_iff.mp h).ne hy
      exact (infEDist_le_edist_of_mem hm).trans_eq
        (by rw [edist_dist,hd,abs_of_nonpos (sub_nonpos.mpr hx.le),neg_sub])
    · rw [infEDist_zero_of_mem (show x ∈ (ball (0:X) R)ᶜ from fun h =>
        hx (mem_ball_zero_iff.mp h))]
      exact zero_le
  · intro y hy
    have hm : R ≤ ‖y‖ := le_of_not_gt fun h => hy (mem_ball_zero_iff.mpr h)
    rw [edist_dist,dist_comm,dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal ((sub_le_sub_right hm _).trans (norm_sub_norm_le _ _))

theorem domain_exterior (T t : ℝ) {R : ℝ} (hr : 0 ≤ R) (x : X) :
    point t x ∈ domain hΛ T (exterior R) ↔
      |t| < T ∧ x ∈ exterior (R + speed hΛ * |t|) := by
  rw [domain,Einstein.CanonicalSlab.strictRegion_point,exterior_distance x hr,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg (speed_pos hΛ).le (abs_nonneg _))]
  exact and_congr_right fun _ => lt_sub_iff_add_lt'.trans Iff.rfl

theorem domain_ball (T t : ℝ) {R : ℝ} (hr : 0 ≤ R) (x : X) :
    point t x ∈ domain hΛ T (ball (0:X) R) ↔
      |t| < T ∧ x ∈ ball (0:X) (R - speed hΛ * |t|) := by
  rw [domain,Einstein.CanonicalSlab.strictRegion_point,ball_distance x hr,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg (speed_pos hΛ).le (abs_nonneg _)),
    mem_ball_zero_iff]
  exact and_congr_right fun _ => lt_sub_comm

end Curvature.WaveAtlas
