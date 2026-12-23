import Curvature.Aggregation.OrientedGram.CrossData
import Curvature.Aggregation.SpectralData
import Curvature.Aggregation.TensorCoarea.Moment
import Curvature.Angular.Forms
import Curvature.Initial.RowRadial.Substitution

/-!
# Radial data on the original angular sphere

Lemma `st:fd136-3:cross-radial`. For a spectral datum `h` on the annulus of size `Λ` the function
`H(v,ω)` is the representative of the radial Plancherel lemma with multiplier `1/λ`, that is
`H(v,ω) = ∫ e^{iλv} λ h(λω) dλ` off an exceptional Borel null set of angles and zero there for all
`v`. Since `|ξ|·|ξ|⁻¹h = h`, its square integral is `2π‖h‖²`.

For the data of the signed angular form the complex vectors `W_X(ω) = P_ω(X)H(u_ω(X),ω)` are Borel
on the product of the closed slab and the sphere, orthogonal to `M_X(ω)`, zero off `E`, and
`R_rad(X) = ∫|W_X|²dσ` is finite and Borel on the closed slab.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ContDiff ENNReal Manifold Real Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere Vec dot embed inner_embed σ)
open Coarea.Polar (radial)
open Initial.Differentiate (unit)
open Initial.RadialPlancherel (Data Multiplier Positive Z profile input weighted φ φ_value
  extension)
open Optical.NormalData (Event)
open Spectral (Datum annulus annulus_support ray_annulus square_polar)
open SpectralSum (SmoothAmp closedSlab mem_closedSlab)

/-! ### The radial representative with multiplier `1/λ` -/

/-- The multiplier `1/λ`. -/
def inverseRadius : Multiplier := fun r => ((r.val : ℝ) : ℂ)⁻¹

theorem inverseRadius_measurable : Measurable inverseRadius :=
  (Complex.measurable_ofReal.comp measurable_subtype_coe).inv

variable {h : Space → ℂ} {Λ : ℝ} {ν : Sphere}

theorem input_inverse (h : Space → ℂ) (ξ : Space) :
    input inverseRadius h ξ = ((‖ξ‖ : ℝ) : ℂ)⁻¹ * h ξ := by
  refine congrArg (· * h ξ) ?_
  by_cases hξ : ‖ξ‖ ∈ Positive
  · exact (extension inverseRadius_measurable).2.1 ⟨‖ξ‖,hξ⟩
  · have h0 : ‖ξ‖ = 0 := le_antisymm (not_lt.mp hξ) (norm_nonneg ξ)
    rw [(extension inverseRadius_measurable).2.2 _ hξ,h0,Complex.ofReal_zero,inv_zero]

/-- `|ξ||ξ|⁻¹h = h`. -/
theorem weighted_inverse (h0 : h 0 = 0) : weighted inverseRadius h = h := by
  funext ξ
  rw [weighted,input_inverse,Complex.real_smul]
  by_cases hξ : ξ = 0
  · rw [hξ,h0,mul_zero,mul_zero]
  · rw [← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)),one_mul]

/-- A datum on the annulus satisfies the hypotheses of the radial Plancherel lemma with this
multiplier. -/
theorem inverse_data (hΛ : 0 < Λ) (d : Datum (annulus Λ) h) : Data inverseRadius h := by
  have hm : Measurable fun ξ : Space => ((‖ξ‖ : ℝ) : ℂ)⁻¹ :=
    (Complex.measurable_ofReal.comp measurable_norm).inv
  have h₁ := (d.mul hm (C := 2/Λ) fun ξ hξ => by
    have h₂ : 0 < Λ/2 := by positivity
    rw [norm_inv,Complex.norm_real,norm_norm]
    exact (inv_anti₀ h₂ hξ.1).trans_eq (inv_div Λ 2)).1
  refine ⟨inverseRadius_measurable,d.borel,?_,?_⟩
  · rw [show input inverseRadius h = fun ξ => ((‖ξ‖ : ℝ) : ℂ)⁻¹ * h ξ from
      funext (input_inverse h)]
    exact h₁.integrable (annulus_support hΛ)
  · rw [weighted_inverse (d.origin (annulus_support hΛ))]
    exact d.square

/-- The radial representative `H(v,ω)` of `h` with multiplier `1/λ`. -/
def radialH (h : Space → ℂ) (v : ℝ) (ν : Sphere) : ℂ := profile inverseRadius h ν v

theorem φ_inverse (h : Space → ℂ) (ν : Sphere) {r : ℝ} (hr : 0 < r) :
    φ inverseRadius h ν r = (r:ℂ) * h (r • (ν : Space)) := by
  have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [φ_value inverseRadius_measurable h ν ⟨r,hr⟩]
  change (r:ℂ)⁻¹ * h (r • (ν : Space)) * (r:ℂ) ^ 2 = _
  field_simp

/-- `H(v,ω) = 0` for every `v` at an exceptional angle. -/
theorem radialH_exceptional (hν : ν ∈ Z inverseRadius h) (v : ℝ) : radialH h v ν = 0 :=
  Initial.RadialPlancherel.profile_zero hν v

/-- `H(v,ω) = ∫ e^{iλv} λ h(λω) dλ` over `[Λ/2,2Λ]` off the exceptional angles. -/
theorem radialH_apply (hΛ : 0 < Λ) (d : Datum (annulus Λ) h) (hν : ν ∉ Z inverseRadius h) (v : ℝ) :
    radialH h v ν = ∫ r in Icc (Λ/2) (2*Λ),
      Complex.exp (Complex.I * ↑(r*v)) * ((r:ℂ) * h (r • (ν : Space))) := by
  have h₁ : radialH h v ν = ∫ r in Ioi (0:ℝ),
      Complex.exp (Complex.I * ↑(r*v)) * ((r:ℂ) * h (r • (ν : Space))) := by
    rw [radialH,Initial.RadialPlancherel.profile_apply hν]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simp only [φ_inverse h ν hr,Atoms.FourierScale.kernel,mul_comm Complex.I]
  rw [h₁]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun r hr => (half_pos hΛ).trans_le hr.1) fun r hr => ?_
  rw [d.off _ fun h₂ => hr.2 ((ray_annulus hr.1 ν).mp h₂),mul_zero,mul_zero]

/-- `H` vanishes at every angle off the cell of the datum. -/
theorem radialH_off (hν : ∀ r : ℝ, 0 < r → h (r • (ν : Space)) = 0) (v : ℝ) :
    radialH h v ν = 0 := by
  by_cases h₁ : ν ∈ Z inverseRadius h
  · exact radialH_exceptional h₁ v
  · rw [radialH,Initial.RadialPlancherel.profile_apply h₁]
    refine (setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_).trans (integral_zero _ _)
    simp only [φ_inverse h ν hr,hν r hr,mul_zero]

/-- The Cauchy--Schwarz inequality on the radial interval, at every angle and every level. -/
theorem radialH_square (hΛ : 0 < Λ) (d : Datum (annulus Λ) h) (v : ℝ) (ν : Sphere) :
    ‖radialH h v ν‖ₑ ^ 2 ≤ volume (Icc (Λ/2) (2*Λ)) *
      ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^2) * ‖h (r • (ν : Space))‖ₑ ^ 2 := by
  by_cases h₁ : ν ∈ Z inverseRadius h
  · rw [radialH_exceptional h₁,enorm_zero,zero_pow two_ne_zero]
    exact zero_le
  have hm : Measurable fun r : ℝ => (r:ℂ) * h (r • (ν : Space)) :=
    Complex.measurable_ofReal.mul (d.borel.comp (measurable_id.smul_const _))
  have h₂ : ‖radialH h v ν‖ₑ ≤ ∫⁻ r in Icc (Λ/2) (2*Λ), ‖(r:ℂ) * h (r • (ν : Space))‖ₑ := by
    rw [radialH_apply hΛ d h₁]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun r => ?_)
    rw [enorm_mul,show ‖Complex.exp (Complex.I * ↑(r*v))‖ₑ = 1 by
      rw [← ofReal_norm,mul_comm,Complex.norm_exp_ofReal_mul_I,ENNReal.ofReal_one],one_mul]
  have h₃ := TensorCoarea.lintegral_square_le (μ := volume.restrict (Icc (Λ/2) (2*Λ)))
    hm.enorm.aemeasurable
  rw [Measure.restrict_apply_univ] at h₃
  refine (pow_le_pow_left' h₂ 2).trans (h₃.trans ?_)
  refine mul_le_mul_right ((lintegral_mono fun r => ?_).trans (lintegral_mono_set
    fun r hr => (half_pos hΛ).trans_le hr.1)) _
  rw [enorm_mul,mul_pow,← ofReal_norm,Complex.norm_real,Real.norm_eq_abs,
    ← ENNReal.ofReal_pow (abs_nonneg r),sq_abs]

/-- `∫|H(v(ω),ω)|²dσ ≤ |B|‖h‖₂²` for every choice of the levels `v(ω)`. -/
theorem radialH_total (hΛ : 0 < Λ) (d : Datum (annulus Λ) h) (v : Sphere → ℝ) :
    ∫⁻ ν, ‖radialH h (v ν) ν‖ₑ ^ 2 ∂σ ≤
      volume (Icc (Λ/2) (2*Λ)) * eLpNorm h 2 volume ^ 2 := by
  rw [square_polar d.borel,← lintegral_const_mul' _ _ measure_Icc_lt_top.ne]
  exact lintegral_mono fun ν => radialH_square hΛ d (v ν) ν

/-- `∬|H(v,ω)|²dv dσ(ω) = 2π‖h‖₂²`. -/
theorem radialH_identity (hΛ : 0 < Λ) (d : Datum (annulus Λ) h) :
    ∫⁻ ν, ∫⁻ v, ‖radialH h v ν‖ₑ ^ 2 ∂volume ∂σ =
      ENNReal.ofReal (2*π) * eLpNorm h 2 volume ^ 2 := by
  refine (inverse_data hΛ d).identity.trans ?_
  rw [weighted_inverse (d.origin (annulus_support hΛ)),Initial.RadialPlancherel.square]

/-! ### The complex vectors of the signed form -/

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p}

theorem joint_continuous {S : ℝ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a : Event → Sphere → G} (ha : SmoothAmp S a) :
    Continuous fun z : ↥(closedSlab S) × Sphere => a z.1 z.2 :=
  ha.continuousOn.comp_continuous (f := fun z : ↥(closedSlab S) × Sphere => (z.1.val,z.2))
    (by fun_prop) fun z => ⟨z.1.2,mem_univ _⟩

namespace CrossData

variable (d : CrossData C)

/-- The phase `u_ω(X)`. -/
def u (x : Event) (θ : Sphere) : ℝ := d.X.phase.u (x.1,x.2,θ)

/-- The angular cell `Ω`. -/
def Ω : Set Sphere := (d.X.system d.choice.j).Ω d.choice.k

/-- The radial representative `H(v,ω)` of `h` with multiplier `1/λ`. -/
def H (v : ℝ) (ν : Sphere) : ℂ := radialH d.choice.h v ν

/-- `W_X(ω) = P_ω(X) H(u_ω(X),ω)`. -/
def W (x : Event) (θ : Sphere) : Vec ℂ := d.H (d.u x θ) θ • embed ℂ (d.P x θ)

/-- `R_rad(X) = ∫ |W_X(ω)|² dσ(ω)`. -/
def radialSquare (x : Event) : ℝ≥0∞ := ∫⁻ θ, ‖d.W x θ‖ₑ ^ 2 ∂σ

theorem datum : Datum (annulus d.Λ) d.choice.h :=
  d.choice.datum.mono (CapSystem.cell_subset _ _)

theorem radial : Data inverseRadius d.choice.h := inverse_data d.Λ_pos d.datum

/-- The datum vanishes on the rays of every angle off `Ω`. -/
theorem ray_off {ν : Sphere} (hν : ν ∉ d.Ω) {r : ℝ} (hr : 0 < r) :
    d.choice.h (r • (ν : Space)) = 0 := by
  refine d.choice.datum.off _ fun h => hν ?_
  have h₁ : unit (r • (ν : Space)) = ν := Initial.RowRadial.unit_ray ν hr
  exact h₁ ▸ h.2

/-- `H(v,ω) = 0` for `ω ∉ Ω`. -/
theorem H_off {ν : Sphere} (hν : ν ∉ d.Ω) (v : ℝ) : d.H v ν = 0 :=
  radialH_off (fun _ hr => d.ray_off hν hr) v

theorem H_borel : Measurable fun z : ℝ × Sphere => d.H z.1 z.2 := d.radial.measurable

variable {d} {x : Event} (hx : x.1 ∈ Icc 0 d.S)

theorem W_square (x : Event) (θ : Sphere) :
    ‖d.W x θ‖ₑ ^ 2 = ‖d.P x θ‖ₑ ^ 2 * ‖d.H (d.u x θ) θ‖ₑ ^ 2 := by
  rw [W,enorm_smul,mul_pow,mul_comm,← ofReal_norm (embed ℂ (d.P x θ)),Angular.norm_embed,
    ofReal_norm]

include hx

/-- `M_X(ω)·W_X(ω) = 0` at every angle. -/
theorem W_tangent (θ : Sphere) : dot (embed ℂ (d.M x θ)) (d.W x θ) = 0 := by
  have h₁ : inner ℂ (embed ℂ (d.M x θ)) (embed ℂ (d.P x θ)) = 0 := by
    have h₂ := SignedPrefix.normal_gradient (X := d.X) hx d.choice.r θ
    rw [PiLp.inner_apply] at h₂ ⊢
    have h₃ : ∑ i, inner ℂ (embed ℂ (d.M x θ) i) (embed ℂ (d.P x θ) i) =
        ((∑ i, inner ℝ (d.M x θ i) (d.P x θ i) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [RCLike.inner_apply]
    rw [h₃]
    exact congrArg Complex.ofReal h₂
  rw [← inner_embed,W,inner_smul_right,h₁,mul_zero]

/-- `W_X = 0` off `E`. -/
theorem W_off (hE : x ∉ d.E) (θ : Sphere) : d.W x θ = 0 := by
  rw [W,d.P_off hx hE,show embed ℂ (0 : Space) = 0 by ext i; simp,smul_zero]

theorem square_off (hE : x ∉ d.E) : d.radialSquare x = 0 := by
  simp [radialSquare,W_off hx hE]

/-- `R_rad(X) < ∞`. -/
theorem square_finite : d.radialSquare x < ⊤ := by
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((d.X.gradientVec_smooth d.choice.r).fibre hx).continuousOn
  have h₁ : d.radialSquare x ≤ ENNReal.ofReal K ^ 2 *
      (volume (Icc (d.Λ/2) (2*d.Λ)) * eLpNorm d.choice.h 2 volume ^ 2) := by
    refine le_trans ?_ (mul_le_mul_right (radialH_total d.Λ_pos d.datum (d.u x)) _)
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun θ => ?_
    rw [W_square]
    refine mul_le_mul_left (pow_le_pow_left' ?_ 2) _
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hK θ (mem_univ θ))
  refine h₁.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    (ENNReal.mul_lt_top measure_Icc_lt_top (ENNReal.pow_lt_top d.datum.square.2)))

omit hx
variable (d)

/-- `W` is Borel on the product of the closed slab and the sphere. -/
theorem W_borel : Measurable fun z : ↥(closedSlab d.S) × Sphere => d.W z.1 z.2 := by
  have h₁ : Continuous fun z : ↥(closedSlab d.S) × Sphere => d.u z.1 z.2 :=
    joint_continuous d.X.phase_smooth
  have h₂ : Continuous fun z : ↥(closedSlab d.S) × Sphere => d.P z.1 z.2 :=
    joint_continuous (d.X.gradientVec_smooth d.choice.r)
  exact (d.H_borel.comp (h₁.measurable.prodMk measurable_snd)).smul
    ((Angular.continuous_embed ℂ).comp h₂).measurable

/-- `R_rad` is Borel on the closed slab. -/
theorem square_borel : Measurable fun x : ↥(closedSlab d.S) => d.radialSquare x :=
  (d.W_borel.enorm.pow_const (2:ℕ)).lintegral_prod_right'

/-- **Lemma** `st:fd136-3:cross-radial`. The radial representative `H` is Borel, zero for `ω ∉ Ω`,
and its square integral is `2π‖h₀‖₂²`. The fields `W` and `R_rad` are Borel on the original product
and on the slab, `R_rad` is finite, both vanish for `X ∉ E`, and `M_X(ω)·W_X(ω) = 0` at all angles.
-/
theorem cross_radial :
    (Measurable fun z : ℝ × Sphere => d.H z.1 z.2) ∧
    (∀ ν ∉ d.Ω, ∀ v, d.H v ν = 0) ∧
    ∫⁻ ν, ∫⁻ v, ‖d.H v ν‖ₑ ^ 2 ∂volume ∂σ =
      ENNReal.ofReal (2*π) * eLpNorm d.choice.h 2 volume ^ 2 ∧
    (Measurable fun z : ↥(closedSlab d.S) × Sphere => d.W z.1 z.2) ∧
    (Measurable fun x : ↥(closedSlab d.S) => d.radialSquare x) ∧
    ∀ x : Event, x.1 ∈ Icc 0 d.S → d.radialSquare x < ⊤ ∧
      (x ∉ d.E → (∀ θ, d.W x θ = 0) ∧ d.radialSquare x = 0) ∧
      ∀ θ, dot (embed ℂ (d.M x θ)) (d.W x θ) = 0 :=
  ⟨d.H_borel,fun _ hν => d.H_off hν,radialH_identity d.Λ_pos d.datum,d.W_borel,d.square_borel,
    fun _ hx => ⟨square_finite hx,fun hE => ⟨W_off hx hE,square_off hx hE⟩,W_tangent hx⟩⟩

end CrossData

end Curvature.Aggregation
