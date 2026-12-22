import Curvature.Initial.PhysicalVelocity.Multipliers
import Curvature.Initial.Rectangular

/-!
# The angular charts as rectangular multipliers

For `st:physical-metric:word-transfer:estimate`, the interval
coordinate is constantly zero. Two opposite hemispheres suffice
to cover the sphere. The corresponding chordal coordinates have
length at most √2 and hence lie in the closed disk of radius π/2.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.PhysicalVelocity
open Angular (Sphere Space)
open CapArea (Frame chart Plane disk)
open Coercivity (smallDisk disk_subset)
open Differentiate (unit unit_measurable)
open Rectangular (Point box region Partial Controlled)

private def dummy (f : Plane → ℂ) (z : Point) := f z.2

private theorem dummy_control {f : Plane → ℂ} {B : ℝ} (hf : ContDiffOn ℝ ∞ f disk)
    (hb : ∀ y ∈ smallDisk, ‖f y‖ ≤ B) : Controlled 0 1 (π/2) B (dummy f) :=
  ⟨hf.continuousOn.comp continuousOn_snd (fun _ hz => disk_subset hz.2),
    fun _ hz => hb _ hz.2⟩

private theorem dummy_zero (f : Plane → ℂ) :
    Partial 0 1 (π/2) 0 (dummy f) (fun _ => 0) := by
  intro z _
  simpa [dummy,Rectangular.axis] using hasDerivAt_const (0:ℝ) (f z.2)

private theorem dummy_partial {f : Plane → ℂ} (hf : ContDiffOn ℝ ∞ f disk) (i : Fin 2) :
    Partial 0 1 (π/2) i.succ (dummy f) (dummy (slot i f)) := by
  intro z hz
  have he : (Rectangular.axis i.succ).2 = Sobolev.axis i := by fin_cases i <;> rfl
  have hh := smooth_diff hf (disk_subset (ball_subset_closedBall hz.2))
  simpa only [dummy,Prod.snd_add,Prod.smul_snd,he,slot,Coercivity.velocity] using!
    hh.hasFDerivAt.hasLineDerivAt (Sobolev.axis i)

theorem Jet.rectangular {f : Plane → ℂ} {B : ℝ} (h : Jet B f) :
    Nonempty (Rectangular.Bounds 0 1 (π/2) B (fun z => f z.2)) := by
  have hB := (norm_nonneg _).trans (h.value 0 (mem_closedBall_self (by positivity)))
  have hz : Controlled 0 1 (π/2) B (fun _ => 0) :=
    ⟨continuousOn_const,fun _ _ => norm_zero.trans_le hB⟩
  have hf (i) := slot_smooth h.smooth i
  exact ⟨⟨fun _ => 0,dummy (slot 0 f),dummy (slot 1 f),fun _ => 0,fun _ => 0,
    dummy (slot 0 (slot 1 f)),fun _ => 0,dummy_zero f,
    dummy_partial h.smooth 0,dummy_partial h.smooth 1,dummy_zero _,dummy_zero _,
    dummy_partial (hf 1) 0,dummy_zero _,dummy_control h.smooth h.value,hz,
    dummy_control (hf 0) (h.first 0),dummy_control (hf 1) (h.first 1),hz,hz,
    dummy_control (slot_smooth (hf 1) 0) (h.second 0 1),hz⟩⟩

def half (ν : Sphere) := {ξ : Space | 0 ≤ CapArea.height ν (unit ξ).val}

theorem half_measurable (ν : Sphere) : MeasurableSet (half ν) :=
  measurableSet_le measurable_const
    ((show Continuous (CapArea.height ν) from continuous_id.inner continuous_const).measurable.comp
      (measurable_subtype_coe.comp unit_measurable))

theorem other (ν : Sphere) : (half ν)ᶜ ⊆ half (-ν) := by
  intro ξ hξ
  change 0 ≤ ⟪(unit ξ).val,-ν.val⟫
  rw [inner_neg_right]
  exact neg_nonneg.mpr (le_of_not_ge hξ)

variable {ν : Sphere} (b : Frame ν)

def coordinates (ξ : Space) : Point := (0,CapArea.inverse b (unit ξ).val)

theorem coordinates_measurable : Measurable (coordinates b) := by
  have hc : Continuous (CapArea.denominator ν) := by
    unfold CapArea.denominator CapArea.height
    fun_prop
  have hm : Measurable (CapArea.inverse b) :=
    hc.measurable.inv.smul (CapArea.drop b).continuous.measurable
  exact measurable_const.prodMk (hm.comp (measurable_subtype_coe.comp unit_measurable))

theorem halves {ξ : Space} (hξ : ξ ∈ half ν) :
    coordinates b ξ ∈ box 0 1 (π/2) ∧ chart b (coordinates b ξ).2 = unit ξ := by
  change 0 ≤ ⟪(unit ξ).val,ν.val⟫ at hξ
  have he : unit ξ ≠ -ν := by
    intro he
    rw [he] at hξ
    change 0 ≤ ⟪-ν.val,ν.val⟫ at hξ
    rw [inner_neg_left,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere] at hξ
    norm_num at hξ
  refine ⟨⟨show (0:ℝ) ∈ Icc 0 (0+1) by norm_num,mem_closedBall_zero_iff.mpr ?_⟩,
    CapArea.right_inv b he⟩
  apply le_of_sq_le_sq _ (by positivity)
  change ‖CapArea.inverse b (unit ξ).val‖^2 ≤ _
  rw [CapArea.inverse_norm b he,CapArea.height]
  nlinarith [Real.pi_gt_three]

theorem Control.at_unit {a : Inversion.Amplitude} {B : ℝ} (ha : Control B a) (x ξ : Space) :
    ‖a (x,unit ξ)‖ ≤ B := by
  suffices ∀ ν : Sphere, ξ ∈ half ν → ‖a (x,unit ξ)‖ ≤ B by
    by_cases h : ξ ∈ half (unit 0)
    · exact this _ h
    exact this _ (other _ h)
  intro ν h
  obtain ⟨hu,he⟩ := halves (CapArea.frame ν) h
  rw [← he]
  exact (ha x _).value _ hu.2

end Curvature.Initial.PhysicalVelocity
