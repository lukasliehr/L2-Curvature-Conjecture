import Curvature.Initial.CapArea.Density
import Curvature.Initial.CapArea.Smooth

/-!
# Area of chordal caps

Lemma 63.2 (`st:fm085-1:cap-area`). The round measure is
the cone measure induced by three-dimensional Lebesgue volume.
The radius-two open cap uses the entire chart. The closed cap
at that radius is the whole sphere.
-/

open Filter MeasureTheory Metric Set Module
open scoped ENNReal Real RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.CapArea
open Angular (Sphere Space σ sphere_mass sphere_mass_ennreal)
variable (ν : Sphere) {r : ℝ} {w : Sphere}

theorem dist_le (w : Sphere) : dist w ν ≤ 2 := by
  rw [Subtype.dist_eq,dist_eq_norm]
  exact (norm_sub_le ..).trans (by simp; norm_num)

theorem dist_antipode : dist (-ν) ν = 2 := by
  rw [Subtype.dist_eq,dist_eq_norm]
  change ‖-ν.val - ν.val‖ = 2
  rw [sub_eq_add_neg,← neg_add,norm_neg,← two_smul ℝ,norm_smul,norm_eq_of_mem_sphere]
  norm_num

theorem chart_measure {C : Set Sphere} (hc : MeasurableSet C) (hsub : C ⊆ {-ν}ᶜ) :
    σ C = volume (disk ∩ chart (frame ν) ⁻¹' C) := by
  let e := frame ν
  have he : C ⊆ chart e '' disk := by rw [chart_range]; exact hsub
  rw [sphere_chart_density Angular.space_finrank_three.out isOpen_ball
    (chart_injective e) ((ambient_smooth e).of_le (by simp)) hc he]
  refine Eq.trans (lintegral_congr_ae (g := fun _ => (1:ℝ≥0∞)) ?_) (by simp; rfl)
  have hm : MeasurableSet disk := measurableSet_ball
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left
    (ae_restrict_mem (μ := (volume : Measure Plane)) hm)] with v hv
  rw [density e hv,ENNReal.ofReal_one]

theorem open_area (hr : 0 ≤ r) (hr' : r ≤ 2) :
    σ (ball ν r) = ENNReal.ofReal (π*r^2) := by
  have hs : ball ν r ⊆ {-ν}ᶜ := by
    intro w hw h
    have hh := mem_ball.mp hw
    rw [show w = -ν from h,dist_antipode] at hh
    exact hr'.not_gt hh
  have he : disk ∩ chart (frame ν) ⁻¹' ball ν r = ball 0 r := by
    ext v
    rw [mem_ball_zero_iff,mem_inter_iff,mem_preimage,mem_ball,Subtype.dist_eq,dist_eq_norm]
    exact ⟨fun h => (chart_radius _ h.1).symm.trans_lt h.2,fun hv =>
      let hv' := disk_iff.mpr (hv.trans_le hr')
      ⟨hv',(chart_radius _ hv').trans_lt hv⟩⟩
  rw [chart_measure ν measurableSet_ball hs,he,EuclideanSpace.volume_ball_fin_two,
    ENNReal.ofReal_mul Real.pi_pos.le,ENNReal.ofReal_pow hr,mul_comm]

theorem closed_area (hr : 0 ≤ r) (hr' : r ≤ 2) :
    σ (closedBall ν r) = ENNReal.ofReal (π*r^2) := by
  rcases hr'.eq_or_lt with rfl|h
  · have he : closedBall ν 2 = univ := eq_univ_of_forall fun x => mem_closedBall.mpr (dist_le ν x)
    rw [he,sphere_mass_ennreal]
    congr 1
    ring
  have hs : closedBall ν r ⊆ {-ν}ᶜ := by
    intro w hw he
    have hh := mem_closedBall.mp hw
    rw [show w = -ν from he,dist_antipode] at hh
    exact h.not_ge hh
  have he : disk ∩ chart (frame ν) ⁻¹' closedBall ν r = closedBall 0 r := by
    ext v
    rw [mem_closedBall_zero_iff,mem_inter_iff,mem_preimage,mem_closedBall,
      Subtype.dist_eq,dist_eq_norm]
    exact ⟨fun hh => (chart_radius _ hh.1).symm.trans_le hh.2,fun hv =>
      let hv' := disk_iff.mpr (hv.trans_lt h)
      ⟨hv',(chart_radius _ hv').trans_le hv⟩⟩
  rw [chart_measure ν measurableSet_closedBall hs,he,EuclideanSpace.volume_closedBall_fin_two,
    ENNReal.ofReal_mul Real.pi_pos.le,ENNReal.ofReal_pow hr,mul_comm]

theorem caps (hr : 0 ≤ r) :
    σ (ball ν r) = ENNReal.ofReal (π * min r 2 ^ 2) ∧
    σ (closedBall ν r) = ENNReal.ofReal (π * min r 2 ^ 2) := by
  rcases le_or_gt r 2 with h|h
  · rw [min_eq_left h]
    exact ⟨open_area ν hr h,closed_area ν hr h⟩
  have ho : ball ν r = univ := eq_univ_of_forall fun x => mem_ball.mpr ((dist_le ν x).trans_lt h)
  have hc : closedBall ν r = univ := eq_univ_of_forall fun x =>
    mem_closedBall.mpr ((dist_le ν x).trans h.le)
  rw [min_eq_right h.le,ho,hc,sphere_mass_ennreal,show (4:ℝ)*π = π*2^2 by ring]
  exact ⟨rfl,rfl⟩

theorem level_null (hr : 0 ≤ r) : σ (sphere ν r) = 0 := by
  rw [← closedBall_sdiff_ball,measure_sdiff ball_subset_closedBall
    measurableSet_ball.nullMeasurableSet (measure_ne_top _ _),
    (caps ν hr).1,(caps ν hr).2,tsub_self]

theorem real_caps (hr : 0 ≤ r) :
    σ.real (ball ν r) = π * min r 2 ^ 2 ∧ σ.real (closedBall ν r) = π * min r 2 ^ 2 := by
  simp only [measureReal_def,(caps ν hr).1,(caps ν hr).2,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ π * min r 2 ^ 2),and_self]

end Curvature.Initial.CapArea
