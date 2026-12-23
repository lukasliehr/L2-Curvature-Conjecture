import Curvature.Aggregation.Caps
import Curvature.Aggregation.Synthesis

/-!
# Cap masses and cap operators

Definition `st:aggregation:caps`, (K2). The mass `γ_ν(h)` is the square root of the integral of
`η_ν|h|²` in polar coordinates and equals `‖η_ν^{1/2}h‖₂`. The operator `A^ν_a h = A_a(η_ν h)` is
the synthesis of the weighted datum. For an annular datum `η_ν h` vanishes off the spectral set of
the cap `B_ν`, so that `A^ν_a h` is the cap integral of Definition `st:angular:cap-def` for a class
of norm at most `γ_ν(h)`.
-/

open Filter IsManifold Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Aggregation

open Angular (Space Sphere ChartPlane σ)
open Coarea.Polar (radial)
open Initial.Differentiate (unit unit_apply unit_measurable)
open Optical.AngularGeometry Optical.PhaseSlab
open TransportCap.Datum (ray_norm unit_ray)
open Spectral

/-! ### The cap integral of a datum on a spectral cap -/

namespace Spectral

variable {f : Space → ℂ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem cap_support (K : SpectralCap) : Support K.spectrum where
  compact := K.spectrum_compact
  origin h0 := by
    obtain ⟨⟨r,θ⟩,⟨hr,-⟩,h1⟩ := h0
    have h2 : 0 < r := (half_pos K.Λ_pos).trans_le hr.1
    have h3 : ‖r • (θ : Space)‖ = 0 := by
      rw [show r • (θ : Space) = 0 from h1,norm_zero]
    rw [ray_norm θ h2] at h3
    exact h2.ne' h3

/-- For a datum on a spectral cap the synthesis is the cap integral. Only the values of the
amplitude on the cap matter. -/
theorem synthesis_cap [CompleteSpace V] (K : SpectralCap) (d : Datum K.spectrum f)
    {φ : Sphere → ℝ} (hφ : Measurable φ) {a : Sphere → V} (ha : StronglyMeasurable a) {C : ℝ}
    (hC : ∀ θ ∈ K.cap, ‖a θ‖ ≤ C) : synthesis φ a f = K.integral φ a f := by
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC _ K.center_mem)
  have h1 : synthesis φ a f = synthesis φ (K.cap.indicator a) f := by
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    by_cases hξ : ξ = 0
    · simp only [hξ,integrand_origin]
    simp only [integrand_apply _ _ _ hξ]
    by_cases hu : unit ξ ∈ K.cap
    · rw [indicator_of_mem hu]
    · have h2 : f ξ = 0 := d.off ξ fun h3 => hu (by
        have h4 : ξ = ‖ξ‖ • (unit ξ : Space) := by
          rw [unit_apply hξ,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ),one_smul]
        rw [h4] at h3
        exact ((K.ray_mem (norm_pos_iff.mpr hξ) (unit ξ)).mp h3).2)
      rw [h2,mul_zero,zero_smul,zero_smul]
  have h2 (θ : Sphere) : ‖K.cap.indicator a θ‖ ≤ C := by
    by_cases hθ : θ ∈ K.cap
    · rw [indicator_of_mem hθ]
      exact hC θ hθ
    · rw [indicator_of_notMem hθ,norm_zero]
      exact h0
  rw [h1,d.synthesis_angular (cap_support K) hφ (ha.indicator K.cap_measurable) h2,
    SpectralCap.integral,← integral_indicator K.cap_measurable]
  refine integral_congr_ae ?_
  have h4 : ∀ᵐ θ ∂σ, θ ∉ exceptional f := (d.plancherel (cap_support K)).good
  filter_upwards [h4] with θ hθ
  by_cases hc : θ ∈ K.cap
  · rw [indicator_of_mem hc,indicator_of_mem hc,F_apply hθ,integral_smul_const]
    simp only [SpectralCap.density,mul_assoc]
  · rw [indicator_of_notMem hc,indicator_of_notMem hc,smul_zero]

/-- A datum on a spectral cap represents a class of cap data with the same norm. -/
theorem Datum.cap_class (K : SpectralCap) (d : Datum K.spectrum f) :
    ∃ k : K.data, K.Represents k f ∧ ‖k‖ₑ = eLpNorm f 2 volume := by
  have h1 : d.square.toLp f ∈ K.data := by
    filter_upwards [d.square.coeFn_toLp] with ξ h1 hξ using h1.trans (d.off ξ hξ)
  have h2 : K.Represents ⟨_,h1⟩ f := ⟨d.borel,d.square.coeFn_toLp.symm,d.off⟩
  exact ⟨⟨_,h1⟩,h2,h2.norm.symm⟩

end Spectral

/-! ### Masses -/

namespace CapSystem

variable {κ : CapConstants} {j : ℕ} (K : CapSystem κ j) {Q : Set Space} {h g : Space → ℂ}
    {ν : Sphere}

/-- The mass `γ_ν(h)`, the nonnegative square root of `∫∫ η_ν(ω)|h(λω)|² λ² dλ dω`. -/
def γ (h : Space → ℂ) (ν : Sphere) : ℝ :=
  √(∫ θ : Sphere, ∫ r in Ioi (0:ℝ), K.η ν θ * ‖h (r • (θ : Space))‖ ^ 2 * r ^ 2 ∂volume ∂σ)

theorem γ_nonneg (h : Space → ℂ) (ν : Sphere) : 0 ≤ K.γ h ν := Real.sqrt_nonneg _

/-- The integrand `η_ν|h|²` of the mass. -/
def massDensity (h : Space → ℂ) (ν : Sphere) (ξ : Space) : ℝ := K.η ν (unit ξ) * ‖h ξ‖ ^ 2

section Mass

variable (hν : ν ∈ K.Γ) (d : Datum Q h)
include hν d

theorem massDensity_integrable : Integrable (K.massDensity h ν) volume := by
  have h1 : Integrable (fun ξ => ‖h ξ‖ ^ 2) volume := d.square.integrable_norm_pow two_ne_zero
  have h2 : Measurable (K.massDensity h ν) :=
    ((K.borel ν hν).comp unit_measurable).mul (d.borel.norm.pow_const 2)
  refine h1.mono' h2.aestronglyMeasurable (.of_forall fun ξ => ?_)
  rw [massDensity,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_left (sq_nonneg _) (K.η_abs hν (unit ξ))

/-- The square of the mass is the integral of `η_ν|h|²`, in polar coordinates and for `dξ`. -/
theorem γ_sq : K.γ h ν ^ 2 =
      ∫ θ : Sphere, ∫ r in Ioi (0:ℝ), K.η ν θ * ‖h (r • (θ : Space))‖ ^ 2 * r ^ 2 ∂volume ∂σ ∧
    K.γ h ν ^ 2 = ∫ ξ, K.η ν (unit ξ) * ‖h ξ‖ ^ 2 := by
  have h1 : ∫ ξ, K.massDensity h ν ξ =
      ∫ θ : Sphere, ∫ r in Ioi (0:ℝ), K.η ν θ * ‖h (r • (θ : Space))‖ ^ 2 * r ^ 2 ∂volume ∂σ := by
    have h2 : Measurable (K.massDensity h ν) :=
      ((K.borel ν hν).comp unit_measurable).mul (d.borel.norm.pow_const 2)
    rw [integral_rays h2.stronglyMeasurable (K.massDensity_integrable hν d)]
    refine integral_congr_ae (.of_forall fun θ => ?_)
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simp only [massDensity,unit_ray θ hr,smul_eq_mul]
    ring
  have h3 : 0 ≤ ∫ ξ, K.massDensity h ν ξ :=
    integral_nonneg fun ξ => mul_nonneg (K.mem ν hν _).1 (sq_nonneg _)
  have h4 : K.γ h ν ^ 2 = ∫ ξ, K.massDensity h ν ξ := by
    rw [γ,Real.sq_sqrt (h1 ▸ h3),h1]
  exact ⟨h4.trans h1,h4⟩

/-- The mass is the norm `‖η_ν^{1/2}h‖` in `L²(dξ)`. -/
theorem γ_norm : ENNReal.ofReal (K.γ h ν) =
    eLpNorm (angularMul (fun θ => √(K.η ν θ)) h) 2 volume := by
  have h1 (ξ : Space) : ‖angularMul (fun θ => √(K.η ν θ)) h ξ‖ₑ ^ 2 =
      ENNReal.ofReal (K.massDensity h ν ξ) := by
    rw [angularMul,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (K.mem ν hν _).1]
    rfl
  have h2 : ENNReal.ofReal (K.γ h ν) ^ 2 =
      eLpNorm (angularMul (fun θ => √(K.η ν θ)) h) 2 volume ^ 2 := by
    rw [Initial.RadialPlancherel.square,lintegral_congr h1,
      ← ofReal_integral_eq_lintegral_ofReal (K.massDensity_integrable hν d)
        (.of_forall fun ξ => mul_nonneg (K.mem ν hν _).1 (sq_nonneg _)),
      ← ENNReal.ofReal_pow (K.γ_nonneg h ν),(K.γ_sq hν d).2]
    rfl
  exact (ENNReal.pow_right_strictMono two_ne_zero).injective h2

/-- The weighted datum `η_ν h` has norm at most `γ_ν(h)`, since `η_ν² ≤ η_ν`. -/
theorem weighted_norm : eLpNorm (angularMul (K.η ν) h) 2 volume ≤ ENNReal.ofReal (K.γ h ν) := by
  rw [K.γ_norm hν d]
  refine eLpNorm_mono fun ξ => ?_
  rw [angularMul,angularMul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (K.mem ν hν _).1,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (by
    nlinarith [(K.mem ν hν (unit ξ)).1,(K.mem ν hν (unit ξ)).2])) (norm_nonneg _)

theorem weighted_datum : Datum Q (angularMul (K.η ν) h) :=
  (d.angularMul (K.borel ν hν) (K.η_abs hν)).1

end Mass

/-- The mass depends only on the class of the datum. -/
theorem γ_congr (hν : ν ∈ K.Γ) {Q' : Set Space} (d : Datum Q h) (d' : Datum Q' g)
    (he : h =ᵐ[volume] g) : K.γ h ν = K.γ g ν := by
  have h1 := K.γ_norm hν d
  rw [eLpNorm_congr_ae (angularMul_congr _ he),← K.γ_norm hν d'] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (K.γ_nonneg h ν) (K.γ_nonneg g ν)).mp h1

/-- A Borel multiplier which is bounded by `s` on the support of the datum costs a factor `s`. -/
theorem γ_multiplier (hν : ν ∈ K.Γ) (d : Datum Q h) {m : Space → ℂ} (hm : Measurable m) {s : ℝ}
    (h0 : 0 ≤ s) (hs : ∀ ξ ∈ Q, ‖m ξ‖ ≤ s) : K.γ (fun ξ => m ξ * h ξ) ν ≤ s * K.γ h ν := by
  have h1 := (d.mul hm hs).1
  refine le_of_sq_le_sq ?_ (mul_nonneg h0 (K.γ_nonneg h ν))
  rw [mul_pow,(K.γ_sq hν h1).2,(K.γ_sq hν d).2,← integral_const_mul]
  refine integral_mono (K.massDensity_integrable hν h1)
    ((K.massDensity_integrable hν d).const_mul _) fun ξ => ?_
  have h2 : ‖m ξ * h ξ‖ ^ 2 ≤ s ^ 2 * ‖h ξ‖ ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    by_cases hξ : ξ ∈ Q
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hs ξ hξ) (norm_nonneg _)
    · rw [d.off ξ hξ,mul_zero,norm_zero,mul_zero]
  calc K.η ν (unit ξ) * ‖m ξ * h ξ‖ ^ 2 ≤ K.η ν (unit ξ) * (s ^ 2 * ‖h ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (K.mem ν hν _).1
    _ = s ^ 2 * (K.η ν (unit ξ) * ‖h ξ‖ ^ 2) := by ring

/-- The squares of the masses add up to the square of the norm of the datum. -/
theorem γ_sum (d : Datum Q h) :
    ENNReal.ofReal (∑ ν ∈ K.Γ, K.γ h ν ^ 2) = eLpNorm h 2 volume ^ 2 := by
  have h1 : ∑ ν ∈ K.Γ, K.γ h ν ^ 2 = ∫ ξ, ‖h ξ‖ ^ 2 := by
    have h2 : ∀ ν ∈ K.Γ, K.γ h ν ^ 2 = ∫ ξ, K.massDensity h ν ξ := fun ν hν => (K.γ_sq hν d).2
    rw [Finset.sum_congr rfl h2,
      ← integral_finsetSum _ fun ν hν => K.massDensity_integrable hν d]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only [massDensity,← Finset.sum_mul,K.sum,one_mul]
  rw [h1,ofReal_integral_eq_lintegral_ofReal (d.square.integrable_norm_pow two_ne_zero)
    (.of_forall fun ξ => sq_nonneg _),Initial.RadialPlancherel.square]
  refine lintegral_congr fun ξ => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

/-! ### Operators -/

section Operators

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {D : NormalSlab J E M} (P : PositivePhase D ChartPlane (univ : Set Sphere)) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The cap operator `A^ν_a h = A_a(η_ν h)`. -/
def op (a : ℝ × M → Sphere → V) (ν : Sphere) (h : Space → ℂ) (p : ℝ × M) : V :=
  field P a (angularMul (K.η ν) h) p

/-- The restriction `A^ν_a(t)h = A^ν_a h|_{Σ_t}`. -/
def sliceOp (a : ℝ × M → Sphere → V) (ν : Sphere) (t : ℝ) (h : Space → ℂ) (x : M) : V :=
  K.op P a ν h (t,x)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The weight can be moved to the amplitude, `A^ν_a h = A_{η_ν a}h`. -/
theorem op_amplitude (a : ℝ × M → Sphere → V) (ν : Sphere) (h : Space → ℂ) :
    K.op P a ν h = field P (fun p θ => (K.η ν θ : ℂ) • a p θ) h :=
  funext fun _ => synthesis_angular_weight _ _ _ _

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem op_congr (a : ℝ × M → Sphere → V) (ν : Sphere) (he : h =ᵐ[volume] g) :
    K.op P a ν h = K.op P a ν g :=
  funext fun _ => synthesis_congr _ _ (angularMul_congr _ he)

/-- The spectral cap of a centre. -/
def spectral (_ : CapSystem κ j) (ν : Sphere) : SpectralCap where
  Λ := 2^j
  c := κ.c
  ν := ν
  one_le := one_le_pow₀ one_le_two
  pos := κ.c_mem.1
  le_half := κ.c_mem.2.trans (by norm_num)

theorem spectral_cap (ν : Sphere) : (K.spectral ν).cap = K.B ν := (K.spectral ν).cap_eq

/-- For an annular datum `η_ν h` is a datum on the spectral cap of ν. -/
theorem spectral_datum (hν : ν ∈ K.Γ) (d : Datum (annulus (2^j)) h) :
    Datum (K.spectral ν).spectrum (angularMul (K.η ν) h) := by
  have h1 := K.weighted_datum hν d
  refine ⟨h1.borel,fun ξ hξ => ?_,h1.square⟩
  by_cases h0 : ξ = 0
  · exact h0 ▸ h1.origin (annulus_support (by positivity))
  by_cases ha : ξ ∈ annulus (2^j)
  · have h4 : ξ = ‖ξ‖ • (unit ξ : Space) := by
      rw [unit_apply h0,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0),one_smul]
    have h2 : unit ξ ∉ K.B ν := fun hB => hξ (by
      rw [h4]
      refine ((K.spectral ν).ray_mem (norm_pos_iff.mpr h0) (unit ξ)).mpr ⟨ha,?_⟩
      rw [K.spectral_cap ν]
      exact hB)
    rw [angularMul,K.η_off hν h2,Complex.ofReal_zero,zero_mul]
  · exact h1.off ξ ha

/-- For an annular datum `η_ν h` represents a class of cap data of norm at most `γ_ν(h)`. -/
theorem exists_class (hν : ν ∈ K.Γ) (d : Datum (annulus (2^j)) h) :
    ∃ k : (K.spectral ν).data, (K.spectral ν).Represents k (angularMul (K.η ν) h) ∧
      ‖k‖ ≤ K.γ h ν := by
  obtain ⟨k,hk,hn⟩ := (K.spectral_datum hν d).cap_class
  refine ⟨k,hk,?_⟩
  have h2 := hn.trans_le (K.weighted_norm hν d)
  rw [← ofReal_norm] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (K.γ_nonneg h ν)).mp h2

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- For an annular datum the cap operator is the operator of Definition `st:angular:cap-def` on the
class of `η_ν h`. -/
theorem op_spectral [CompleteSpace V] (hν : ν ∈ K.Γ) (d : Datum (annulus (2^j)) h)
    {k : (K.spectral ν).data} (hk : (K.spectral ν).Represents k (angularMul (K.η ν) h))
    {a : ℝ × M → Sphere → V} {p : ℝ × M} (hp : p.1 ∈ J.carrier) (ha : StronglyMeasurable (a p))
    {C : ℝ} (hC : ∀ θ ∈ K.B ν, ‖a p θ‖ ≤ C) :
    K.op P a ν h p = (K.spectral ν).operator (fun θ => P.u (p.1,p.2,θ)) (a p) k := by
  have h3 : Measurable fun θ : Sphere => P.u (p.1,p.2,θ) :=
    (phase_borel P).of_uncurry_left (x := (⟨p,hp,mem_univ _⟩ : ↥(space J M)))
  rw [hk.operator_eq]
  exact synthesis_cap (K.spectral ν) (K.spectral_datum hν d) h3 ha
    fun θ hθ => hC θ (K.spectral_cap ν ▸ hθ)

end Operators

end CapSystem

end Curvature.Aggregation
