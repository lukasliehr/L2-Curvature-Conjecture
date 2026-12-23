import Curvature.Aggregation.SpectralSum.Complexified
import Curvature.Aggregation.SpectralSum.Symbols

/-!
# The operators `A_q` of the physical error

For Definition `st:fd147-1:operators`. For a jointly continuous amplitude `q` with values in a
complex vector space and a Borel datum on a compact annulus the integral
`A_qh(t,x) = ∫ e^{iλu(t,x,ω)}q(t,x,ω)h(ξ)dξ` converges absolutely, does not depend on the
representative and equals the integral for `λ²dλdω`, with Borel integrands on the product. For a
smooth amplitude the output is continuous with a continuous spatial differential on the closed
slab and `∂_v(A_qh) = A_{∂_vq}h - iA_{b⁻¹g(N,v)q}(λh)`.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere σ)
open AssembledError (synthesis_integrable)
open Initial.Differentiate (unit)
open Spectral hiding annulus
open Strichartz (inversePower radialPower)

namespace SpectralSum

/-! ### Data on compact annuli -/

/-- The compact annulus `{δ ≤ |ξ| ≤ A}`. -/
abbrev band (δ A : ℝ) : Set Space := Optical.Lapse.FixedExterior.annulus δ A

variable {δ A : ℝ} {h : Space → ℂ}

theorem band_support (hδ : 0 < δ) : Support (band δ A) where
  compact := (isCompact_closedBall (0:Space) A).of_isClosed_subset
    (Optical.Lapse.FixedExterior.annulus_closed δ A)
      fun _ h => mem_closedBall_zero_iff.mpr h.2
  origin h := by
    have h1 : δ ≤ ‖(0:Space)‖ := h.1
    rw [norm_zero] at h1
    exact absurd hδ (not_lt.mpr h1)

/-- The annulus `𝒜_Λ = {Λ/2 ≤ |ξ| ≤ 2Λ}` is compact. -/
theorem annulus_band (Λ : ℝ) : Spectral.annulus Λ = band (Λ/2) (2*Λ) := rfl

/-- The half-open shell `I_j = {2^j ≤ |ξ| < 2^{j+1}}`. -/
def octave (j : ℕ) : Set Space := {ξ | 2^j ≤ ‖ξ‖ ∧ ‖ξ‖ < 2^(j+1)}

theorem octave_measurable (j : ℕ) : MeasurableSet (octave j) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

theorem octave_band (j : ℕ) : octave j ⊆ band (2^j) (2*2^j) := fun ξ h =>
  ⟨h.1,by have h1 := h.2.le; rwa [pow_succ'] at h1⟩

/-- `I_j ⊆ 𝒜_Λ` for `Λ = 2^j`. -/
theorem octave_annulus (j : ℕ) : octave j ⊆ Spectral.annulus (2^j) := fun ξ h => by
  have h1 : (0:ℝ) < 2^j := by positivity
  exact ⟨by linarith [(octave_band j h).1],(octave_band j h).2⟩

/-- A class in `L²(dξ)` which vanishes a.e. off a compact annulus has a Borel representative which
is zero off the annulus. -/
theorem exists_band_datum (k : Lp ℂ 2 (volume : Measure Space))
    (hk : ∀ᵐ ξ, ξ ∉ band δ A → k ξ = 0) : ∃ h, Datum (band δ A) h ∧ h =ᵐ[volume] k := by
  obtain ⟨h,hh⟩ := exists_representative
    (Optical.Lapse.FixedExterior.annulus_closed δ A).measurableSet (⟨k,hk⟩ : classes (band δ A))
  exact ⟨h,hh.datum,hh.ae_eq⟩

/-- `‖h‖₁ ≤ |B_{A+1}|^{1/2}‖h‖₂ < ∞`. -/
theorem mean_band (d : Datum (band δ A) h) :
    ∫⁻ ξ, ‖h ξ‖ₑ ≤ volume (ball (0:Space) (A+1)) ^ (1/2:ℝ) * eLpNorm h 2 volume ∧
      volume (ball (0:Space) (A+1)) ^ (1/2:ℝ) * eLpNorm h 2 volume < ⊤ := by
  have h1 : band δ A ⊆ ball (0:Space) (A+1) := fun ξ h =>
    mem_ball_zero_iff.mpr (h.2.trans_lt (lt_add_one A))
  exact ⟨(d.mono h1).mean,ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    measure_ball_lt_top.ne) d.square.eLpNorm_lt_top⟩

/-- The first absolute moment is at most `(1+A)‖h‖₁`. -/
theorem moment_band (d : Datum (band δ A) h) :
    ∫⁻ ξ, ENNReal.ofReal (1 + ‖ξ‖) * ‖h ξ‖ₑ ≤ ENNReal.ofReal (1 + A) * ∫⁻ ξ, ‖h ξ‖ₑ := by
  rw [← lintegral_const_mul _ d.borel.enorm]
  refine lintegral_mono fun ξ => ?_
  by_cases hξ : ξ ∈ band δ A
  · have h1 : ‖ξ‖ ≤ A := hξ.2
    gcongr
  · simp only [d.off ξ hξ,enorm_zero,mul_zero,le_refl]

/-- Multiplication by `λ^m` keeps the annulus. -/
theorem radial_band (d : Datum (band δ A) h) (m : ℕ) :
    Datum (band δ A) (radialPower m h) ∧
      eLpNorm (radialPower m h) 2 volume ≤ ENNReal.ofReal (A^m) * eLpNorm h 2 volume := by
  refine d.mul (m := fun ξ => (‖ξ‖ : ℂ)^m)
    ((Complex.measurable_ofReal.comp measurable_norm).pow_const m) fun ξ hξ => ?_
  rw [norm_pow,Complex.norm_real,norm_norm]
  exact pow_le_pow_left₀ (norm_nonneg ξ) hξ.2 m

/-- Multiplication by `λ^{-m}`, with the value zero at the origin, keeps the annulus. -/
theorem inverse_band (hδ : 0 < δ) (d : Datum (band δ A) h) (m : ℕ) :
    Datum (band δ A) (inversePower m h) ∧
      eLpNorm (inversePower m h) 2 volume ≤ ENNReal.ofReal ((δ^m)⁻¹) * eLpNorm h 2 volume := by
  refine d.mul (m := fun ξ => ((‖ξ‖ : ℂ)^m)⁻¹)
    ((Complex.measurable_ofReal.comp measurable_norm).pow_const m).inv fun ξ hξ => ?_
  rw [norm_inv,norm_pow,Complex.norm_real,norm_norm]
  exact inv_anti₀ (pow_pos hδ m) (pow_le_pow_left₀ hδ.le hξ.1 m)

end SpectralSum

namespace SignedPrefix

open SpectralSum

variable {c : Extension.Classical.Choices} {B : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters B} {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {q q' : ℝ × Space → Sphere → V}
    {δ A : ℝ} {h : Space → ℂ} {x : ℝ × Space}

/-- The operator `A_qh(t,x) = ∫ e^{iλu(t,x,ω)}q(t,x,ω)h(ξ)dξ` with `λ = |ξ|` and `ω = ξ/λ`, whose
integrand is zero at `ξ = 0`, for an amplitude with values in a complex vector space. -/
def synth (q : ℝ × Space → Sphere → V) (h : Space → ℂ) (x : ℝ × Space) : V :=
  field X.phase q h x

/-- Where the amplitude vanishes the output is zero. -/
theorem synth_zero (hq : ∀ θ, q x θ = 0) (h : Space → ℂ) : X.synth q h x = 0 := by
  refine integral_eq_zero_of_ae (.of_forall fun ξ => ?_)
  by_cases hξ : ξ = 0
  · rw [hξ,integrand_origin]; rfl
  · rw [integrand_apply _ _ _ hξ,hq,smul_zero]; rfl

/-- The output depends only on the class of the datum. -/
theorem synth_congr {g : Space → ℂ} (hg : h =ᵐ[volume] g) (q : ℝ × Space → Sphere → V) :
    X.synth q h = X.synth q g :=
  funext fun x => synthesis_congr (fun θ => X.phase.u (x.1,x.2,θ)) (q x) hg

/-- The output depends only on the values of the amplitude at the point. -/
theorem synth_amplitude (hq : ∀ θ, q x θ = q' x θ) (h : Space → ℂ) :
    X.synth q h x = X.synth q' h x := by
  have h1 : q x = q' x := funext hq
  change synthesis _ (q x) h = synthesis _ (q' x) h
  rw [h1]

section Point

variable (hx : x.1 ∈ Icc 0 S)
include hx

theorem phase_fibre : Continuous fun θ : Sphere => X.phase.u (x.1,x.2,θ) :=
  X.phase_smooth.fibre hx

/-- The integral converges absolutely. -/
theorem synth_integrable (hq : Continuous (q x)) (hh : Integrable h) :
    Integrable (integrand (fun θ => X.phase.u (x.1,x.2,θ)) (q x) h) volume :=
  synthesis_integrable (X.phase_fibre hx) hq hh

/-- The integral in polar coordinates, for the measure `λ²dλdω`. -/
theorem synth_polar (hq : Continuous (q x)) (hh : Integrable h) (hm : Measurable h) :
    X.synth q h x = ∫ ω : Sphere, ∫ l in Ioi (0:ℝ), l ^ 2 •
      ((Complex.exp (Complex.I * ↑(l * X.phase.u (x.1,x.2,ω))) * h (l • (ω : Space))) • q x ω)
        ∂volume ∂σ := by
  have h1 : StronglyMeasurable (integrand (fun θ => X.phase.u (x.1,x.2,θ)) (q x) h) :=
    integrand_measurable (X.phase_fibre hx).measurable hq.stronglyMeasurable hm
  refine (integral_rays h1 (X.synth_integrable hx hq hh)).trans ?_
  refine integral_congr_ae (.of_forall fun ω => ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
  exact congrArg (l^2 • ·) (integrand_ray _ _ _ ω hl)

/-- The operator is linear in the amplitude. -/
theorem synth_combine (hq : Continuous (q x)) (hq' : Continuous (q' x)) (hh : Integrable h)
    (z w : ℂ) : X.synth (fun x θ => z • q x θ + w • q' x θ) h x =
      z • X.synth q h x + w • X.synth q' h x :=
  synthesis_amplitude (X.synth_integrable hx hq hh) (X.synth_integrable hx hq' hh) z w

/-- The operator is linear in the datum. -/
theorem synth_data {g : Space → ℂ} (hq : Continuous (q x)) (hh : Integrable h)
    (hg : Integrable g) (z w : ℂ) : X.synth q (z • h + w • g) x =
      z • X.synth q h x + w • X.synth q g x :=
  synthesis_data (X.synth_integrable hx hq hh) (X.synth_integrable hx hq hg) z w

/-- Complex linear maps of the fibre pass under the integral. -/
theorem synth_map [CompleteSpace V] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [CompleteSpace W] (L : V →L[ℂ] W) (hq : Continuous (q x)) (hh : Integrable h) :
    L (X.synth q h x) = X.synth (fun x θ => L (q x θ)) h x :=
  synthesis_map L (X.synth_integrable hx hq hh)

end Point

omit X in
theorem slab_continuous {Y : Type*} [TopologicalSpace Y] {f : ℝ × Space → Sphere → Y}
    (hf : ContinuousOn (fun z : (ℝ × Space) × Sphere => f z.1 z.2) (closedSlab S ×ˢ univ)) :
    Continuous fun z : ↥(closedSlab S) × Sphere => f z.1.val z.2 :=
  hf.comp_continuous (f := fun z : ↥(closedSlab S) × Sphere => (z.1.val,z.2)) (by fun_prop)
    fun z => ⟨z.1.2,mem_univ _⟩

/-- The integrands are Borel on the product of the slab and the frequency space. -/
theorem synth_borel (hq : ContinuousOn (fun z : (ℝ × Space) × Sphere => q z.1 z.2)
    (closedSlab S ×ˢ univ)) (hm : Measurable h) :
    StronglyMeasurable fun z : ↥(closedSlab S) × Space =>
      integrand (fun θ => X.phase.u (z.1.val.1,z.1.val.2,θ)) (q z.1.val) h z.2 :=
  Optical.Lapse.FixedExterior.integrand_borel
    (φ := fun (y : ↥(closedSlab S)) θ => X.phase.u (y.val.1,y.val.2,θ)) (a := fun y => q y.val)
    (slab_continuous
      (f := fun x θ => X.phase.u (x.1,x.2,θ)) X.phase_smooth.continuousOn).measurable
    (slab_continuous hq).stronglyMeasurable hm

end SignedPrefix

end Curvature.Aggregation
