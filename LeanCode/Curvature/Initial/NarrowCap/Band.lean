import Curvature.Initial.NarrowCap.Scale
import Curvature.Initial.Differentiate.Basic

/-!
# Frequency coordinates on a closed chordal cap

For `st:initial-coercivity:narrow-cap`, the frequency band is the
image of the box in radial and chordal coordinates. Its inverse
coordinates are Borel on the full frequency space, including at the
arbitrary value assigned to the direction of the zero frequency.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.NarrowCap
open Angular (Sphere Space planeAt)
open CapArea (Frame Plane disk chart lift)
open Coercivity (velocity gradient size smallDisk)
open Inversion (Seed)
open Bounds (Φ)
open Sobolev (axis)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

open Differentiate (unit unit_apply unit_measurable)
open Rectangular (Point)

variable {ν : Sphere} (b : Frame ν) {B R Λ h : ℝ} (s : Scales B R Λ h)

def frequency (Λ h : ℝ) (u : Point) := (Λ*u.1) • (chart b (h • u.2)).val

def band (B Λ h R : ℝ) := frequency b Λ h '' domain B R

def coordinates (Λ h : ℝ) (ξ : Space) : Point :=
  (‖ξ‖ / Λ,h⁻¹ • CapArea.inverse b (unit ξ).val)

theorem coordinates_measurable (Λ h : ℝ) : Measurable (coordinates b Λ h) := by
  have hc : Continuous (CapArea.denominator ν) := by
    unfold CapArea.denominator CapArea.height
    fun_prop
  have hm : Measurable (CapArea.inverse b) :=
    hc.measurable.inv.smul (CapArea.drop b).continuous.measurable
  exact (measurable_norm.div_const _).prodMk ((show Measurable (fun _ : Space => h⁻¹) from measurable_const).smul
    (hm.comp (measurable_subtype_coe.comp unit_measurable)))

theorem domain_compact (B R : ℝ) : IsCompact (domain B R) :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

include s

theorem band_compact : IsCompact (band b B Λ h R) := by
  have hh : ContinuousOn (fun u : Point => CapArea.image b (h • u.2)) (domain B R) :=
    (CapArea.smooth_image b).continuousOn.comp (continuous_snd.const_smul h).continuousOn
      fun _ hu => Coercivity.disk_subset (s.small hu)
  exact (domain_compact B R).image_of_continuousOn ((continuousOn_const.mul continuousOn_fst).smul
    (hh.congr fun _ hu => CapArea.chart_apply b (Coercivity.disk_subset (s.small hu))))

theorem freq_norm {u : Point} (hu : u ∈ domain B R) :
    ‖frequency b Λ h u‖ = Λ*u.1 := by
  have hr := (one_div_pos.mpr s.positive.1).trans_le (Scales.interval_mem hu).1
  rw [frequency,norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_of_nonneg
    (mul_pos s.positive.2.2 hr).le]

theorem freq_unit {u : Point} (hu : u ∈ domain B R) :
    unit (frequency b Λ h u) = chart b (h • u.2) := by
  have hr := (one_div_pos.mpr s.positive.1).trans_le (Scales.interval_mem hu).1
  have hp := mul_pos s.positive.2.2 hr
  have hn : frequency b Λ h u ≠ 0 :=
    norm_ne_zero_iff.mp ((freq_norm b s hu).trans_ne hp.ne')
  apply Subtype.ext
  rw [unit_apply hn,freq_norm b s hu,frequency,inv_smul_smul₀ hp.ne']

theorem left {u : Point} (hu : u ∈ domain B R) :
    coordinates b Λ h (frequency b Λ h u) = u := by
  rw [coordinates,freq_norm b s hu,freq_unit b s hu,CapArea.left_inv b
    (Coercivity.disk_subset (s.small hu)),inv_smul_smul₀ s.width.ne',
    mul_div_cancel_left₀ _ s.positive.2.2.ne']

theorem injective : InjOn (frequency b Λ h) (domain B R) :=
  (show LeftInvOn (coordinates b Λ h) (frequency b Λ h) (domain B R) from
    fun _ hu => left b s hu).injOn

theorem coordinates_mem : MapsTo (coordinates b Λ h) (band b B Λ h R) (domain B R) := by
  rintro _ ⟨u,hu,rfl⟩
  rwa [left b s hu]

theorem right {ξ : Space} (hξ : ξ ∈ band b B Λ h R) :
    frequency b Λ h (coordinates b Λ h ξ) = ξ := by
  obtain ⟨u,hu,rfl⟩ := hξ
  rw [left b s hu]

theorem mem_band {ξ : Space} : ξ ∈ band b B Λ h R ↔
    ‖ξ‖ ∈ Icc (Λ/B) (B*Λ) ∧ dist (unit ξ) ν ≤ h*R := by
  obtain ⟨hb,hr,hΛ⟩ := s.positive
  constructor
  · rintro ⟨u,hu,rfl⟩
    rw [freq_norm b s hu,freq_unit b s hu]
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (Scales.interval_mem hu).1 hΛ.le
    · rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left (Scales.interval_mem hu).2 hΛ.le
    · change dist (chart b (h • u.2)).val ν.val ≤ _
      rw [dist_eq_norm,CapArea.chart_radius b (Coercivity.disk_subset (s.small hu)),
        norm_smul,Real.norm_of_nonneg s.width.le]
      exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hu.2) s.width.le
  rintro ⟨hξ,ht⟩
  have hn : ξ ≠ 0 := norm_ne_zero_iff.mp ((div_pos hΛ hb).trans_le hξ.1).ne'
  have hu : unit ξ ≠ -ν := by
    intro he
    rw [he] at ht
    change dist (-ν.val) ν.val ≤ _ at ht
    rw [dist_eq_norm,neg_sub_left,norm_neg,← two_smul ℝ,norm_smul,norm_eq_of_mem_sphere,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at ht
    linarith [s.disk,Real.pi_lt_four]
  refine ⟨coordinates b Λ h ξ,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · change 1/B ≤ ‖ξ‖/Λ
    rw [le_div_iff₀ hΛ,mul_comm,← div_eq_mul_one_div]
    exact hξ.1
  · change ‖ξ‖/Λ ≤ 1/B + (B-1/B)
    rw [add_sub_cancel,div_le_iff₀ hΛ]
    exact hξ.2
  · change h⁻¹ • CapArea.inverse b (unit ξ).val ∈ closedBall (0:Plane) R
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr s.width.le),
      inv_mul_le_iff₀ s.width]
    have hi := CapArea.inverse_mem b hu
    have hc := CapArea.chart_radius b hi
    rw [CapArea.right_inv b hu] at hc
    rw [← hc]
    exact (dist_eq_norm ..).symm.trans_le ht
  change (Λ * (‖ξ‖ / Λ)) • (chart b (h • h⁻¹ • CapArea.inverse b (unit ξ).val)).val = ξ
  rw [smul_inv_smul₀ s.width.ne',CapArea.right_inv b hu,unit_apply hn,
    mul_div_cancel₀ _ hΛ.ne',smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]

end Curvature.Initial.NarrowCap
