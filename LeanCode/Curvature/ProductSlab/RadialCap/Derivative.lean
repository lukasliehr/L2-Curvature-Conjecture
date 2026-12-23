import Curvature.ProductSlab.RadialCap.Operators
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Frame derivatives of annular waves

The second part of Lemma `st:fd161-2:radial-cap`. An annular wave is differentiated under the
integral at interior times. In polar coordinates its derivative in `e_j` is the angular integral of
`i(e_ju)` times the positive transform of the radial section, hence the operator `M_{Y,j,σ}`.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Real Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Atoms (FourierScale.integral_rep FourierScale.kernel FourierScale.ordinary)
open Atoms.Radial (W raw measurable_raw product transform)
open Impulse (integral_polar_angular unit_ray)
open Initial.Differentiate (unit unit_measurable)
open Restart.Completed.Annular (waveIntegral)
open Strichartz (Annular)
open Wave (Point)
open Wave.Normal

section Radial

variable {f : Space → ℂ}

/-- The transform of the radial sections of f, as a function of the angle and the level. -/
def levelTransform (f : Space → ℂ) (z : Sphere × ℝ) : ℂ :=
  FourierScale.ordinary (fun r => raw f (z.1,r)) z.2

theorem kernel_measurable : Measurable fun z : ℝ × ℝ => FourierScale.kernel z.1 z.2 :=
  Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
    (measurable_fst.mul measurable_snd)).mul measurable_const)

theorem levelTransform_measurable (hf : Measurable f) : Measurable (levelTransform f) := by
  have h : Measurable fun z : (Sphere × ℝ) × ℝ =>
      FourierScale.kernel z.2 z.1.2 * raw f (z.1.1,z.2) :=
    (kernel_measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).mul
      ((measurable_raw hf).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- An annular class has a Borel version which vanishes off a ball. -/
theorem annular_version (h : Annular f) : ∃ g : Space → ℂ, Measurable g ∧ Annular g ∧
    f =ᵐ[volume] g ∧ ∃ R : ℝ, ∀ ξ, R < ‖ξ‖ → g ξ = 0 := by
  obtain ⟨r₁,r₂,-,-,hA⟩ := h.support
  let A : Set Space := {ξ | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂}
  have hA' : MeasurableSet A :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have he : f =ᵐ[volume] A.indicator (h.memLp.1.mk f) := by
    filter_upwards [hA,h.memLp.1.ae_eq_mk] with ξ h₁ h₂
    by_cases hξ : ξ ∈ A
    · rw [indicator_of_mem hξ,h₂]
    · rw [indicator_of_notMem hξ,h₁ hξ]
  exact ⟨_,h.memLp.1.stronglyMeasurable_mk.measurable.indicator hA',h.congr he,he,r₂,
    fun ξ hξ => indicator_of_notMem (fun k => not_lt.mpr k.2 hξ) _⟩

/-- The integral formula for the transform of a class with bounded support. -/
theorem transform_level (hf : Measurable f) {R : ℝ} (hR : ∀ ξ, R < ‖ξ‖ → f ξ = 0) {w : W}
    (hw : w.rep =ᵐ[volume] f) : transform w =ᵐ[product] levelTransform f := by
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (Lp.stronglyMeasurable (transform w)).measurable (levelTransform_measurable hf))).mpr ?_
  filter_upwards [Atoms.Radial.slices hf hw] with θ ⟨h₂,_,h₃⟩
  have hs : Function.support (fun r => raw f (θ,r)) ⊆ Icc 0 R := fun r hr => by
    by_contra hn
    refine hr ?_
    change (if 0 < r then r ^ 3 • f (r • (θ : Space)) else 0) = 0
    by_cases h₀ : 0 < r
    · rw [if_pos h₀,hR _ ((unit_ray θ h₀).1.symm ▸ not_le.mp fun h => hn ⟨h₀.le,h⟩),smul_zero]
    · exact if_neg h₀
  have hi : Integrable (fun r => raw f (θ,r)) volume :=
    (integrableOn_iff_integrable_of_support_subset hs).mp
      ((h₂.mono_measure Measure.restrict_le_self).integrable one_le_two)
  rw [Fourier.ProductL2.slice_eq h₂] at h₃
  exact h₃.trans (FourierScale.integral_rep hi h₂).2.2

theorem first_moment (h : Annular f) : Integrable (fun ξ => (‖ξ‖:ℂ) * f ξ) volume := by
  refine ((h.moment 1).sub h.integrable).congr (.of_forall fun ξ => ?_)
  change (1 + ‖ξ‖) ^ 1 • f ξ - f ξ = _
  rw [Complex.real_smul]
  push_cast
  ring

end Radial

namespace Product

variable {S : ℝ} (P : Product S) (hS : 0 < S) (ε : Sign) {f : Space → ℂ}

theorem interior_nhds {p : Point 3} (hp : p ∈ (openStrip 0 S : Set (Point 3))) :
    strip 0 S ∈ 𝓝 p :=
  mem_of_superset ((openStrip 0 S).isOpen.mem_nhds hp) openStrip_subset

/-- The derivative of `e^{i|ξ|u_{σ,ω}}f(ξ)` in the point of the slab, with `ω = ξ/|ξ|`. -/
def waveD (f : Space → ℂ) (p : Point 3) (ξ : Space) : Point 3 →L[ℝ] ℂ :=
  (f ξ * (Complex.exp (Complex.I * (‖ξ‖:ℂ) * (P.u ε (unit ξ) p : ℂ)) * (Complex.I * (‖ξ‖:ℂ)))) •
    Complex.ofRealCLM.comp (fderivWithin ℝ (P.u ε (unit ξ)) (strip 0 S) p)

include hS

theorem phase_measurable {p : Point 3} (hp : p ∈ strip 0 S) :
    Measurable fun ξ : Space => Complex.exp (Complex.I * (‖ξ‖:ℂ) * (P.u ε (unit ξ) p : ℂ)) := by
  have hc : Continuous fun θ : Sphere => P.u ε θ p :=
    ((P.smooth_u ε).continuous hS).comp_continuous
      (f := fun θ : Sphere => ((p,θ) : Point 3 × Sphere)) (by fun_prop) fun θ => ⟨hp,mem_univ θ⟩
  exact Complex.measurable_exp.comp ((measurable_const.mul (Complex.measurable_ofReal.comp
    measurable_norm)).mul (Complex.measurable_ofReal.comp (hc.measurable.comp unit_measurable)))

theorem waveD_measurable (hf : Measurable f) {p : Point 3} (hp : p ∈ strip 0 S) :
    AEStronglyMeasurable (P.waveD ε f p) volume := by
  have hc : Continuous fun θ : Sphere => fderivWithin ℝ (P.u ε θ) (strip 0 S) p :=
    ((P.smooth_u ε).deriv_continuous hS).comp_continuous
      (f := fun θ : Sphere => ((p,θ) : Point 3 × Sphere)) (by fun_prop) fun θ => ⟨hp,mem_univ θ⟩
  have hd := (ContinuousLinearMap.compL ℝ (Point 3) ℝ ℂ Complex.ofRealCLM).continuous.comp
    hc |>.stronglyMeasurable.comp_measurable unit_measurable
  exact ((hf.mul ((P.phase_measurable hS ε hp).mul (measurable_const.mul
    (Complex.measurable_ofReal.comp measurable_norm)))).stronglyMeasurable.smul
      hd).aestronglyMeasurable

omit hS in
theorem waveD_norm (p : Point 3) (ξ : Space) : ‖P.waveD ε f p ξ‖ ≤
    ‖fderivWithin ℝ (P.u ε (unit ξ)) (strip 0 S) p‖ * ‖(‖ξ‖:ℂ) * f ξ‖ := by
  have he : ‖Complex.exp (Complex.I * (‖ξ‖:ℂ) * (P.u ε (unit ξ) p : ℂ))‖ = 1 := by
    rw [show Complex.I * (‖ξ‖:ℂ) * (P.u ε (unit ξ) p : ℂ) =
      ((‖ξ‖ * P.u ε (unit ξ) p : ℝ):ℂ) * Complex.I by push_cast; ring,Complex.norm_exp_ofReal_mul_I]
  have hc : ‖Complex.ofRealCLM.comp (fderivWithin ℝ (P.u ε (unit ξ)) (strip 0 S) p)‖ ≤
      ‖fderivWithin ℝ (P.u ε (unit ξ)) (strip 0 S) p‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq ?_
    rw [Complex.ofRealCLM_norm,one_mul]
  rw [waveD,norm_smul,norm_mul,norm_mul,he,norm_mul,norm_mul,Complex.norm_I]
  calc _ ≤ ‖f ξ‖ * (1 * (1 * ‖(‖ξ‖:ℂ)‖)) *
        ‖fderivWithin ℝ (P.u ε (unit ξ)) (strip 0 S) p‖ :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

/-- Differentiation of an annular wave under the integral at interior times. -/
theorem wave_hasDeriv (hf : Measurable f) (ha : Annular f) {p : Point 3}
    (hp : p ∈ (openStrip 0 S : Set (Point 3))) :
    Integrable (P.waveD ε f p) volume ∧ HasFDerivAt (P.wave ε f) (∫ ξ, P.waveD ε f p ξ) p := by
  obtain ⟨δ,hδ,hb⟩ := nhds_basis_closedBall.mem_iff.mp ((openStrip 0 S).isOpen.mem_nhds hp)
  have hb' : closedBall p δ ⊆ strip 0 S := hb.trans openStrip_subset
  obtain ⟨M,hM⟩ := ((isCompact_closedBall p δ).prod (isCompact_univ (X := Sphere))
    ).exists_bound_of_continuousOn
      (((P.smooth_u ε).deriv_continuous hS).mono (prod_mono hb' Subset.rfl))
  have hB {x : Point 3} (hx : x ∈ closedBall p δ) (ξ : Space) :
      ‖P.waveD ε f x ξ‖ ≤ M * ‖(‖ξ‖:ℂ) * f ξ‖ :=
    (P.waveD_norm ε x ξ).trans (mul_le_mul_of_nonneg_right (hM (x,unit ξ) ⟨hx,mem_univ _⟩)
      (norm_nonneg _))
  have hi := (first_moment ha).norm.const_mul M
  have hm := P.waveD_measurable hS ε hf (openStrip_subset hp)
  refine ⟨hi.mono' hm (.of_forall (hB (mem_closedBall_self hδ.le))),?_⟩
  have hF {x : Point 3} (hx : x ∈ strip 0 S) : Measurable fun ξ : Space => if ξ = 0 then 0 else
      Complex.exp (Complex.I * (‖ξ‖:ℂ) * (P.u ε (unit ξ) x : ℂ)) * f ξ :=
    Measurable.ite (measurableSet_singleton _) measurable_const
      ((P.phase_measurable hS ε hx).mul hf)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (closedBall_mem_nhds p hδ) ?_ ?_ hm
    (.of_forall fun ξ x hx => hB hx ξ) hi ?_
  · exact mem_of_superset (closedBall_mem_nhds p hδ) fun x hx => (hF (hb' hx)).aestronglyMeasurable
  · refine ha.integrable.norm.mono' (hF (openStrip_subset hp)).aestronglyMeasurable
      (.of_forall fun ξ => ?_)
    split_ifs
    · rw [norm_zero]
      exact norm_nonneg _
    · rw [norm_mul,show Complex.I * (‖ξ‖:ℂ) * (P.u ε (unit ξ) p : ℂ) =
        ((‖ξ‖ * P.u ε (unit ξ) p : ℝ):ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I,one_mul]
  · filter_upwards [Measure.ae_ne volume (0 : Space)] with ξ hξ x hx
    simp only [if_neg hξ]
    have hu := ((((P.smooth_u ε).fixed hS (unit ξ)).differentiableOn (by simp) x
      (hb' hx)).hasFDerivWithinAt.hasFDerivAt (interior_nhds (hb hx)))
    have h := (((Complex.ofRealCLM.hasFDerivAt.comp x hu).const_mul
      (Complex.I * (‖ξ‖:ℂ))).cexp.mul_const (f ξ))
    refine h.congr_fderiv ?_
    rw [waveD,smul_smul,smul_smul,mul_assoc]
    rfl

/-- The frame derivative of an annular wave in polar coordinates. -/
theorem legD_wave (j : Fin 4) (hf : Measurable f) (ha : Annular f) {p : Point 3}
    (hp : p ∈ (openStrip 0 S : Set (Point 3))) : P.legD j (P.wave ε f) p =
      ∫ θ, P.weight j ε (p,θ) * levelTransform f (P.level ε (p,θ)) ∂Angular.σ := by
  obtain ⟨hi,hd⟩ := P.wave_hasDeriv hS ε hf ha hp
  have hp' := openStrip_subset hp
  rw [P.legD_eq hS j hp' hd.differentiableAt.differentiableWithinAt,
    hd.hasFDerivWithinAt.fderivWithin (strip_unique hS p hp'),
    ContinuousLinearMap.integral_apply hi,
    integral_polar_angular (hi.apply_continuousLinearMap (P.leg j p))]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  change _ = P.weight j ε (p,θ) * ∫ r, FourierScale.kernel r (P.u ε θ p) * raw f (θ,r)
  rw [← integral_const_mul,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0:ℝ))
    fun r hr => by
      rw [show raw f (θ,r) = 0 from if_neg hr,mul_zero,mul_zero]]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  obtain ⟨h₁,h₂⟩ := unit_ray θ hr
  have hl := P.legD_eq hS j hp' (((P.smooth_u ε).fixed hS θ).differentiableOn (by simp) p hp')
  have hk : raw f (θ,r) = r ^ 3 • f (r • (θ : Space)) := if_pos hr
  change r ^ 2 • ((f (r • (θ : Space)) * _) • Complex.ofRealCLM (fderivWithin ℝ
    (P.u ε (unit (r • (θ : Space)))) (strip 0 S) p (P.leg j p))) = _
  rw [h₁,h₂,← hl,hk,FourierScale.kernel,weight,Complex.real_smul,Complex.real_smul,smul_eq_mul,
    Complex.ofRealCLM_apply,show ((r * P.u ε θ p : ℝ):ℂ) * Complex.I =
      Complex.I * (r:ℂ) * (P.u ε θ p : ℂ) by push_cast; ring]
  push_cast
  ring

end Product

/-- The derivative in `e_j` of the wave of an annular class f is `M_{Y,j,σ}f`. -/
theorem Product.Eikonal.wave_derivative {S : ℝ} {P : Product S} (H : P.Eikonal) (L : ℝ)
    (j : Fin 4) (ε : Sign) {f : Space → ℂ} (ha : Annular f) {w : W} (hw : w.rep =ᵐ[volume] f) :
    P.legD j (P.wave ε f) =ᵐ[P.volumeOn (Impulse.cylinder S L)] H.capIntegral ε L j w := by
  obtain ⟨g,hg,ha',he,R,hR⟩ := annular_version ha
  refine EventuallyEq.trans ?_ (H.capIntegral_ae ε L j (transform_level hg hR (hw.trans he))).symm
  have hi : ∀ᵐ p ∂P.volumeOn (Impulse.cylinder S L), p ∈ (openStrip 0 S : Set (Point 3)) := by
    refine (P.volumeOn_ac _).ae_le ?_
    rw [Impulse.cylinder_measure]
    refine Measure.quasiMeasurePreserving_fst.ae (p := fun t => ((t,0) : Point 3) ∈
      (openStrip 0 S : Set (Point 3))) ?_ |>.mono fun p hp => ⟨hp.1,mem_univ _⟩
    filter_upwards [Ioo_ae_eq_Icc.symm.mem_iff,ae_restrict_mem measurableSet_Icc] with t h₁ h₂
    exact ⟨h₁.mp h₂,mem_univ _⟩
  filter_upwards [hi] with p hp
  rw [P.wave_congr ε he,P.legD_wave H.pos ε j hg ha' hp]

end Curvature.ProductSlab.FixedPhase
