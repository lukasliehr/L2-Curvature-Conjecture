import Curvature.Initial.Propagation.Norms.Running

/-!
# Continuity of the bulk L² norm before comparison

Use the positive speed and the coordinate volume density in
the original graph chart. The speed bound is individual to
the chosen prefix. The decay hypothesis gives an integrable
majorant on every horizontal plane.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Propagation.Norms
open Parabolic.Graph (Field Ambient Label Plane Φ slope weight labels labels_mem W W_pos)
open Continuity (times box region dV a rho Prefix box_mono)
open GraphTail (Decay chart box_measurable tail tail_pos tail_le tail_integrable)
variable {b t A : ℝ} {g k : Field} {f dt F : Label → ℝ}
    (hp : Prefix b f dt) (hd : Local.Prepared 1 g k)
    (hb : -1 ≤ b) (hs : ∀ w ∈ box b, ‖slope f w‖ ≤ 1)
    (hu : ∃ D : ℝ, ∀ w ∈ box b, dt w ≤ D) (hF : Decay b F A)

def integrand (g : Field) (f dt F : Label → ℝ) (w : Label) :=
  dt w * √(g (Φ f w)).det * ‖F w‖^2

def sectionMass (g : Field) (f dt F : Label → ℝ) (s : ℝ) :=
  ∫ y, integrand g f dt F (s,y)

include hp hd hF in
theorem integrand_continuous : ContinuousOn (integrand g f dt F) (box b) :=
  (hp.time.continuous.mul
    (hd.metric.continuous.matrix_det.sqrt.comp_continuousOn (continuous_Φ hp))).mul
      (hF.cont.norm.pow 2)

include hp in
theorem integrand_nonneg {w : Label} (hw : w ∈ box b) :
    0 ≤ integrand g f dt F w :=
  mul_nonneg (mul_nonneg (hp.positive w hw).le (Real.sqrt_nonneg _)) (sq_nonneg _)

include hd in
theorem det_bounded : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, √(g x).det ≤ K := by
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:Ambient) 1).exists_bound_of_continuousOn
    hd.metric.continuous.matrix_det.sqrt.continuousOn
  refine ⟨max 1 K,zero_le_one.trans (le_max_left _ _),fun x => ?_⟩
  rcases le_total ‖x‖ 1 with h|h
  · exact (Real.le_norm_self _).trans ((hK x (mem_closedBall_zero_iff.mpr h)).trans
      (le_max_right _ _))
  rw [(hd.exterior_closed x h).1,Matrix.det_one,Real.sqrt_one]
  exact le_max_left _ _

include hp hd hu hF in
theorem majorant : ∃ C : ℝ, ∀ w ∈ box b, ‖integrand g f dt F w‖ ≤ C * tail w.2 := by
  obtain ⟨D,hD⟩ := hu
  obtain ⟨K,hK,hg⟩ := det_bounded hd
  refine ⟨D*K*A^2,fun w hw => ?_⟩
  have hp' := (hp.positive w hw).le
  have hz := hp'.trans (hD w hw)
  have hn : ‖F w‖ ^ 2 ≤ A^2 * tail w.2 := by
    rw [Real.norm_eq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hF.bound w hw) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (tail_pos _).le (tail_le _) (by decide))
      (sq_nonneg _)
  rw [Real.norm_of_nonneg (integrand_nonneg hp hw),integrand,mul_assoc (D*K)]
  exact mul_le_mul (mul_le_mul (hD w hw) (hg _) (Real.sqrt_nonneg _) hz)
    hn (sq_nonneg _) (mul_nonneg hz hK)

include hp hd hu hF in
theorem section_continuous : ContinuousOn (sectionMass g f dt F) (times b) := by
  obtain ⟨C,hC⟩ := majorant hp hd hu hF
  have hc := integrand_continuous hp hd hF
  refine continuousOn_of_dominated (F := fun s y => integrand g f dt F (s,y))
    (fun s hs => (Parabolic.Graph.slice_continuous hc hs).aestronglyMeasurable) ?_
    (tail_integrable.const_mul C) (.of_forall fun y => ?_)
  · exact fun s hs => .of_forall fun y => hC (s,y) ⟨hs,trivial⟩
  · exact hc.comp (continuousOn_id.prodMk continuousOn_const) fun _ hs => ⟨hs,trivial⟩

include hp hd hu hF in
theorem bulk_sq (ht : t ∈ times b) :
    Continuity.bulk t g f 2 F ^ (2:ℝ) =
      ENNReal.ofReal (∫ s in times t, sectionMass g f dt F s) := by
  have h := shorter hp ht
  have hr : Decay t F A :=
    ⟨hF.nonneg,hF.cont.mono (box_mono ht.2),fun w hw => hF.bound w (box_mono ht.2 hw)⟩
  have hm := (((continuous_a h hd).mul (continuous_rho h hd)).aemeasurable (μ := volume)
    (box_measurable t)).ennreal_ofReal
  have hv := (hr.cont.aemeasurable (μ := volume) (box_measurable t)).enorm.pow_const (2:ℝ)
  have hc := integrand_continuous h hd hr
  have hg := (hc.aemeasurable (μ := volume) (box_measurable t)).ennreal_ofReal
  have he : (∫⁻ w in box t, (fun w => ENNReal.ofReal (a g f dt w * rho g f w)) w *
      ‖F w‖ₑ ^ (2:ℝ)) = ∫⁻ w in box t, ENNReal.ofReal (integrand g f dt F w) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (box_measurable t)] with w hw
    rw [density hd,integrand,ENNReal.ofReal_mul
      (mul_nonneg (h.positive w hw).le (Real.sqrt_nonneg _)),ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm,ENNReal.rpow_ofNat]
  have hm' : AEMeasurable (fun w => ENNReal.ofReal (a g f dt w * rho g f w))
      (volume.restrict (box t)) := hm
  have hi : eLpNorm F 2 (chart t g f dt) ^ (2:ℝ) =
      ∫⁻ w in box t, ENNReal.ofReal (integrand g f dt F w) := by
    have hh := GraphTail.norm_power F (chart t g f dt) (by norm_num : (1:ℝ) ≤ 2)
    rw [ENNReal.ofReal_ofNat] at hh
    rw [hh,chart,lintegral_withDensity_eq_lintegral_mul₀ hm' hv]
    exact he
  rw [transfer h hd hr,hi,GraphTail.box_volume]
  rw [GraphTail.box_volume] at hg
  rw [lintegral_prod _ hg]
  have ht' : times t ⊆ times b := Icc_subset_Icc_right ht.2
  have h₀ (s) (hs : s ∈ times t) : 0 ≤ sectionMass g f dt F s :=
    integral_nonneg fun y => integrand_nonneg h (show (s,y) ∈ box t from ⟨hs,trivial⟩)
  have h₁ := ((section_continuous hp hd hu hF).mono ht').integrableOn_compact
    (μ := volume) isCompact_Icc
  rw [ofReal_integral_eq_lintegral_ofReal h₁ ((ae_restrict_mem measurableSet_Icc).mono h₀)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  obtain ⟨C,hC⟩ := majorant hp hd hu hF
  exact (ofReal_integral_eq_lintegral_ofReal ((tail_integrable.const_mul C).mono'
    (Parabolic.Graph.slice_continuous hc hs).aestronglyMeasurable
    (.of_forall fun y => hC _ ⟨ht' hs,show y ∈ univ from trivial⟩))
    (.of_forall fun y => integrand_nonneg h (show (s,y) ∈ box t from ⟨hs,trivial⟩))).symm

include hp hd in
theorem bulk (_hb : -1 ≤ b) (_hs : ∀ w ∈ box b, ‖slope f w‖ ≤ 1)
    (hu : ∃ D : ℝ, ∀ w ∈ box b, dt w ≤ D) (hF : Decay b F A) :
    ContinuousOn (fun t => Continuity.bulk t g f 2 F) (Icc (-1) b) := by
  have hc := section_continuous hp hd hu hF
  have hi := intervalIntegral.continuousOn_primitive_Icc
    (hc.integrableOn_compact (μ := volume) isCompact_Icc)
  refine ((ENNReal.continuous_rpow_const (y := (2:ℝ)⁻¹)).comp_continuousOn
    (ENNReal.continuous_ofReal.comp_continuousOn
      (hi.mono (fun _ ht => sub_times ht)))).congr ?_
  intro t ht
  simp only [Function.comp_apply,← bulk_sq hp hd hu hF (sub_times ht),← ENNReal.rpow_mul,
    mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0),ENNReal.rpow_one]

end Curvature.Initial.Propagation.Norms
