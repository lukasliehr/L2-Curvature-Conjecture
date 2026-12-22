import Curvature.Initial.NarrowCap.Estimate

/-!
# One narrow cap by rectangular differences

Lemma 59.2 (`st:initial-coercivity:narrow-cap`). The constant is
chosen before the scale, width, centre, frame and input. At a
spatial point with a vanishing amplitude the phase need not
satisfy any angular bound. The comparison uses the continuous
representative of the actual unitary Fourier inverse.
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

open Rectangular (Point box)
open Differentiate (unit unit_measurable normalization)
open PhaseExponential (e)
open Fourier.Normalization (representative)
open FIO (Scalar)

variable {ν : Sphere} (b : Frame ν) {B R Λ h J A C δ : ℝ} (s : Scales B R Λ h)
    {p : Seed} (hp : Smooth p) (hJ : Center p ν J) (hj : 0 < J) (hc : 0 ≤ C)
    {a : Amplitude} {f : Scalar}

theorem flat_bound {x : Space} (ha : ∀ w : Sphere, ∀ j ≤ 2,
    size (fun w => p (x,w)) j w ≤ C) : AffineBound p x C := by
  refine ⟨0,?_⟩
  rw [show subtract p x 0 = (fun w => p (x,w)) from funext fun _ => by simp [subtract]]
  exact ha

theorem inverse_ae (hf : supported (band b B Λ h R) f) (s : Scales B R Λ h) :
    ⇑(FIO.frequency.symm f) =ᵐ[volume] representative 1 (⇑f) := by
  have he := (Coercivity.scalar_integrals (input_integrable b s hf) (Lp.memLp f)).2.2
  rwa [Lp.toLp_coeFn] at he

include s hp hJ in
theorem transform_measurable (ha : Borel B R a) (f : Scalar) :
    Measurable (transform b B Λ h R p a f) := by
  rw [funext (transform_eq b s p a f)]
  have he := (modified_measurable b hp hJ Λ h ha).comp
    ((measurable_fst : Measurable (Prod.fst : Space × Space → Space)).prodMk
      ((coordinates_measurable b Λ h).comp measurable_snd))
  exact ((kernel_measurable hJ f).mul he).stronglyMeasurable.integral_prod_right'.measurable

include s hp in
theorem transform_integrable (ha : Admissible B R C A p a) (f : Scalar) (x : Space) :
    IntegrableOn (fun ξ => e (‖ξ‖ * p (x,unit ξ)) * a x (coordinates b Λ h ξ) * f ξ)
      (band b B Λ h R) := by
  have hS := band_compact b s
  have hf := (integrable_indicator_iff hS.measurableSet).mp
    (integrable_cut f hS.measurableSet hS.measure_lt_top)
  have he : Measurable (fun ξ => e (‖ξ‖ * p (x,unit ξ))) :=
    exp_measurable.comp (measurable_norm.mul (hp.continuous.measurable.comp
      (measurable_const.prodMk unit_measurable)))
  have hm := (((he.mul ((ha.borel.extend_measurable.of_uncurry_left (x := x)).comp
    (coordinates_measurable b Λ h))).mul (Lp.stronglyMeasurable f).measurable)).aestronglyMeasurable
      (μ := volume.restrict (band b B Λ h R))
  refine (hf.norm.const_mul A).mono' (hm.congr ?_) ?_
  · filter_upwards [ae_restrict_mem hS.measurableSet] with ξ hξ
    simp only [Function.comp_apply,Pi.mul_apply,extend_eq (coordinates_mem b s hξ)]
  · filter_upwards [ae_restrict_mem hS.measurableSet] with ξ hξ
    rw [norm_mul,norm_mul,PhaseExponential.e,Complex.norm_exp_ofReal_mul_I,one_mul]
    exact mul_le_mul_of_nonneg_right
      ((Classical.choice (ha.partials x)).value.bound _ (coordinates_mem b s hξ)) (norm_nonneg _)

include s hp hJ hj hc in
theorem transform_mem (ha : Admissible B R C A p a) (f : Scalar) :
    MemLp (transform b B Λ h R p a f) 2 volume :=
  ⟨(transform_measurable b s hp hJ ha.borel f).aestronglyMeasurable,
    (estimate b s hp hJ hj hc ha f).trans_lt ENNReal.ofReal_lt_top⟩

theorem narrow_cap (B R C J : ℝ) (hb : 2 ≤ B) (hr : 1 ≤ R) (hc : 0 ≤ C) (hj : 0 < J) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Λ h : ℝ}, Scales B R Λ h →
      ∀ {ν : Sphere} (b : Frame ν) {p : Seed}, Smooth p → Center p ν J →
      ∀ {f : Scalar}, supported (band b B Λ h R) f →
        (∀ {A : ℝ} {a : Amplitude}, Admissible B R C A p a →
          eLpNorm (transform b B Λ h R p a f) 2 volume ≤ ENNReal.ofReal (K * A * ‖f‖)) ∧
        ∀ δ ∈ Icc 0 C, (∀ x, AffineBound p x δ) →
          eLpNorm (fun x => transform b B Λ h R p (fun _ _ => 1) f x -
            representative 1 (⇑f) (Φ p ν x)) 2 volume ≤ ENNReal.ofReal (K * δ * ‖f‖) := by
  refine ⟨constant B R C J,constant_pos hb hr hc hj,?_⟩
  intro Λ h s ν b p hp hJ f hf
  exact ⟨fun ha => estimate b s hp hJ hj hc ha f,
    fun _ hd ha => comparison b s hp hJ hj hc hd ha hf⟩

end Curvature.Initial.NarrowCap
