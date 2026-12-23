import Curvature.Initial.RadialPlancherel
import Curvature.Measure.PolarIntegral
import Curvature.Measure.Representative
import Curvature.TransportCap.Radial

/-!
# Spectral data and their radial transform

Definition `st:gp1-s136:spectral`, the part without a slab. A spectral datum is a Borel function on
the frequency space with finite `L²` norm which vanishes off a compact set `E` not containing the
origin. Hölder's inequality on `E` gives both integrability conditions of the radial Plancherel
lemma with multiplier one. Hence `F_h(s,ω)` is a Borel function, zero at the exceptional angles,
which are a Borel null set independent of `s`, and off a null set of angles it depends only on the
class of the datum.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.Aggregation.Spectral

open Angular (Space Sphere σ)
open Coarea.Polar (radial weight polar_nonneg)
open Initial.Differentiate (unit unit_apply unit_measurable)
open Initial.RadialPlancherel (Data Z profile input weighted φ input_one weighted_measurable)

/-! ### Data -/

/-- A compact set of frequencies which does not contain the origin. -/
structure Support (E : Set Space) : Prop where
  compact : IsCompact E
  origin : (0:Space) ∉ E

/-- A Borel function on the frequency space with finite `L²(dξ)` norm which is zero at every point
outside `E`. -/
structure Datum (E : Set Space) (h : Space → ℂ) : Prop where
  borel : Measurable h
  off : ∀ ξ ∉ E, h ξ = 0
  square : MemLp h 2 volume

/-- A spectral datum is a function of this kind for some compact set without the origin. -/
def IsDatum (h : Space → ℂ) : Prop := ∃ E, Support E ∧ Datum E h

/-- The annulus `𝒜_Λ = {ξ : Λ/2 ≤ |ξ| ≤ 2Λ}`. The data of `L²(𝒜_Λ)` are the functions `h` with
`Datum (annulus Λ) h`. -/
def annulus (Λ : ℝ) : Set Space := {ξ | Λ/2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2*Λ}

theorem annulus_support {Λ : ℝ} (hΛ : 0 < Λ) : Support (annulus Λ) where
  compact := by
    have h1 : IsClosed (annulus Λ) :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    exact (isCompact_closedBall (0:Space) (2*Λ)).of_isClosed_subset h1 fun ξ hξ => by
      rw [mem_closedBall_zero_iff]
      exact hξ.2
  origin h0 := by
    have h1 : Λ/2 ≤ ‖(0:Space)‖ := h0.1
    rw [norm_zero] at h1
    linarith

theorem ray_annulus {Λ r : ℝ} (hr : 0 < r) (ω : Sphere) :
    r • (ω : Space) ∈ annulus Λ ↔ Λ/2 ≤ r ∧ r ≤ 2*Λ := by
  rw [annulus,mem_setOf_eq,TransportCap.Datum.ray_norm ω hr]

variable {E E' : Set Space} {h g : Space → ℂ}

/-- The measure `dξ` is `λ² dλ dω` in polar coordinates, so that this is the norm of the datum. -/
theorem square_polar (hh : Measurable h) : eLpNorm h 2 volume ^ 2 =
    ∫⁻ ω : Sphere, ∫⁻ r in Ioi (0:ℝ),
      ENNReal.ofReal (r^2) * ‖h (r • (ω : Space))‖ₑ ^ 2 ∂volume ∂σ :=
  (Initial.RadialPlancherel.square h volume).trans (polar_nonneg (hh.enorm.pow_const 2)).2.1

namespace Datum

theorem isDatum (d : Datum E h) (hE : Support E) : IsDatum h := ⟨E,hE,d⟩

theorem mono (d : Datum E h) (hE : E ⊆ E') : Datum E' h :=
  ⟨d.borel,fun ξ hξ => d.off ξ fun h1 => hξ (hE h1),d.square⟩

theorem origin (d : Datum E h) (hE : Support E) : h 0 = 0 := d.off 0 hE.origin

theorem add (d : Datum E h) (e : Datum E g) : Datum E (h + g) :=
  ⟨d.borel.add e.borel,fun ξ hξ => by rw [Pi.add_apply,d.off ξ hξ,e.off ξ hξ,add_zero],
    d.square.add e.square⟩

theorem smul (d : Datum E h) (z : ℂ) : Datum E (z • h) :=
  ⟨d.borel.const_smul z,fun ξ hξ => by rw [Pi.smul_apply,d.off ξ hξ,smul_zero],
    d.square.const_smul z⟩

/-- A Borel multiplier which is bounded by `C` on the support costs a factor `C`. -/
theorem mul (d : Datum E h) {m : Space → ℂ} (hm : Measurable m) {C : ℝ}
    (hC : ∀ ξ ∈ E, ‖m ξ‖ ≤ C) : Datum E (fun ξ => m ξ * h ξ) ∧
      eLpNorm (fun ξ => m ξ * h ξ) 2 volume ≤ ENNReal.ofReal C * eLpNorm h 2 volume := by
  have h1 (ξ : Space) : ‖m ξ * h ξ‖ ≤ C * ‖h ξ‖ := by
    by_cases hξ : ξ ∈ E
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC ξ hξ) (norm_nonneg _)
    · rw [d.off ξ hξ,mul_zero,norm_zero,mul_zero]
  have h2 : Measurable fun ξ => m ξ * h ξ := hm.mul d.borel
  exact ⟨⟨h2,fun ξ hξ => by rw [d.off ξ hξ,mul_zero],
    d.square.of_le_mul h2.aestronglyMeasurable (.of_forall h1)⟩,
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall h1) 2⟩

/-- The absolute integral of a datum is bounded by the volume of the support. -/
theorem mean (d : Datum E h) : ∫⁻ ξ, ‖h ξ‖ₑ ≤ volume E ^ (1/2 : ℝ) * eLpNorm h 2 volume := by
  have h1 : ∫⁻ ξ, ‖h ξ‖ₑ = ∫⁻ ξ in E, ‖h ξ‖ₑ :=
    (setLIntegral_eq_of_support_subset fun ξ hξ => by
      by_contra h2
      exact hξ (by simp [d.off ξ h2])).symm
  have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict E)
    (one_le_two : (1:ℝ≥0∞) ≤ 2) d.borel.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm,Measure.restrict_apply_univ] at h2
  have h3 : 1/(1:ℝ≥0∞).toReal - 1/(2:ℝ≥0∞).toReal = (1/2 : ℝ) := by norm_num
  rw [h3,mul_comm] at h2
  rw [h1]
  refine h2.trans ?_
  gcongr
  exact Measure.restrict_le_self

theorem integrable (d : Datum E h) (hE : Support E) : Integrable h volume := by
  refine ⟨d.borel.aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr (d.mean.trans_lt ?_)⟩
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    hE.compact.measure_lt_top.ne) d.square.2

/-- Both integrability conditions of the radial Plancherel lemma hold with multiplier one. -/
theorem plancherel (d : Datum E h) (hE : Support E) : Data 1 h := by
  have ha : input 1 h = h := funext fun ξ => by
    by_cases hξ : ξ = 0
    · rw [hξ,(Initial.RadialPlancherel.origin (m := 1) measurable_const h).1,d.origin hE]
    · exact input_one h hξ
  obtain ⟨R,hR⟩ := hE.compact.isBounded.exists_norm_le
  refine ⟨measurable_const,d.borel,ha.symm ▸ d.integrable hE,?_⟩
  refine d.square.of_le_mul (c := R)
    (weighted_measurable measurable_const d.borel).aestronglyMeasurable (.of_forall fun ξ => ?_)
  rw [weighted,congrFun ha ξ,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
  by_cases hξ : ξ ∈ E
  · exact mul_le_mul_of_nonneg_right (hR ξ hξ) (norm_nonneg _)
  · rw [d.off ξ hξ,norm_zero,mul_zero,mul_zero]

end Datum

/-! ### The radial transform -/

/-- The exceptional angles of the radial transform with multiplier one. -/
def exceptional (h : Space → ℂ) : Set Sphere := Z 1 h

/-- The radial transform `F_h(s,ω) = ∫₀^∞ e^{iλs} h(λω) λ² dλ`, with the value zero for every `s`
at the exceptional angles. -/
def F (h : Space → ℂ) (s : ℝ) (ω : Sphere) : ℂ := profile 1 h ω s

/-- The absolute radial integral `J_h(ω) = ∫₀^∞ |h(λω)| λ² dλ`, zero at the exceptional angles. -/
def J (h : Space → ℂ) (ω : Sphere) : ℝ≥0∞ :=
  (exceptional h)ᶜ.indicator (fun ω => ∫⁻ r, weight (fun ξ => ‖h ξ‖ₑ) (r,ω) ∂radial) ω

theorem φ_one (h : Space → ℂ) (ω : Sphere) {r : ℝ} (hr : 0 < r) :
    φ 1 h ω r = h (r • (ω : Space)) * (r:ℂ) ^ 2 := by
  have h1 := Initial.RadialPlancherel.φ_value (m := 1) measurable_const h ω ⟨r,hr⟩
  rw [h1,Pi.one_apply,one_mul]

/-- An angle is exceptional if one of the integrals of `|h(λω)|λ²` and `|h(λω)|²λ⁴` diverges. -/
theorem mem_exceptional {ω : Sphere} : ω ∈ exceptional h ↔
    (∫⁻ r in Ioi (0:ℝ), ‖h (r • (ω : Space)) * (r:ℂ) ^ 2‖ₑ) = ⊤ ∨
      (∫⁻ r in Ioi (0:ℝ), ‖h (r • (ω : Space)) * (r:ℂ) ^ 2‖ₑ ^ 2) = ⊤ := by
  have h1 : Initial.RadialPlancherel.mass 1 h ω =
      ∫⁻ r in Ioi (0:ℝ), ‖h (r • (ω : Space)) * (r:ℂ) ^ 2‖ₑ :=
    setLIntegral_congr_fun measurableSet_Ioi fun r hr => by rw [φ_one h ω hr]
  have h2 : Initial.RadialPlancherel.energy 1 h ω =
      ∫⁻ r in Ioi (0:ℝ), ‖h (r • (ω : Space)) * (r:ℂ) ^ 2‖ₑ ^ 2 :=
    setLIntegral_congr_fun measurableSet_Ioi fun r hr => by rw [φ_one h ω hr]
  rw [← h1,← h2]
  rfl

theorem F_exceptional {ω : Sphere} (hω : ω ∈ exceptional h) (s : ℝ) : F h s ω = 0 :=
  Initial.RadialPlancherel.profile_zero hω s

theorem F_apply {ω : Sphere} (hω : ω ∉ exceptional h) (s : ℝ) : F h s ω =
    ∫ r in Ioi (0:ℝ), Complex.exp (Complex.I * ↑(r*s)) * h (r • (ω : Space)) * (r:ℂ) ^ 2 := by
  rw [F,Initial.RadialPlancherel.profile_apply hω]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  simp only [φ_one h ω hr,Atoms.FourierScale.kernel,mul_comm Complex.I,mul_assoc]

theorem F_le (h : Space → ℂ) (s : ℝ) (ω : Sphere) : ‖F h s ω‖ₑ ≤ J h ω := by
  by_cases hω : ω ∈ exceptional h
  · rw [F_exceptional hω,enorm_zero]
    exact zero_le
  · rw [J,indicator_of_mem hω,F_apply hω]
    refine (enorm_integral_le_lintegral_enorm _).trans
      (setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun r hr => ?_))
    have h1 : ‖Complex.exp (Complex.I * ↑(r*s))‖ = 1 := by
      rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I _
    have h2 : ‖(r:ℂ) ^ 2‖ = r ^ 2 := by
      rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg (le_of_lt hr)]
    rw [weight,← ofReal_norm,norm_mul,norm_mul,h1,h2,one_mul,mul_comm,
      ENNReal.ofReal_mul (sq_nonneg r),ofReal_norm]

namespace Datum

variable (d : Datum E h) (hE : Support E)
include d hE

/-- The exceptional angles form a Borel set of round measure zero. -/
theorem exceptional_null : MeasurableSet (exceptional h) ∧ σ (exceptional h) = 0 :=
  (d.plancherel hE).exceptional

theorem F_borel : Measurable fun z : ℝ × Sphere => F h z.1 z.2 := (d.plancherel hE).measurable

theorem F_continuous (ω : Sphere) : Continuous fun s => F h s ω := (d.plancherel hE).continuous ω

theorem J_borel : Measurable (J h) :=
  ((polar_nonneg d.borel.enorm).2.2.2).indicator (d.exceptional_null hE).1.compl

theorem J_total : ∫⁻ ω, J h ω ∂σ = ∫⁻ ξ, ‖h ξ‖ₑ := by
  rw [(polar_nonneg d.borel.enorm).2.1]
  refine lintegral_congr_ae ?_
  have h1 : ∀ᵐ ω ∂σ, ω ∉ exceptional h := (d.plancherel hE).good
  filter_upwards [h1] with ω hω
  exact indicator_of_mem hω _

/-- For equivalent representatives the transforms agree for every `s`, off one null set of
angles. -/
theorem F_congr (e : Datum E g) (he : h =ᵐ[volume] g) : ∀ᵐ ω ∂σ, ∀ s, F h s ω = F g s ω :=
  (d.plancherel hE).profile_congr e.borel he

theorem F_linear (e : Datum E g) (z w : ℂ) :
    ∀ᵐ ω ∂σ, ∀ s, F (z • h + w • g) s ω = z * F h s ω + w * F g s ω :=
  (d.plancherel hE).profile_linear (e.plancherel hE) z w

end Datum

/-! ### Classes and their representatives -/

/-- The square integrable classes which vanish almost everywhere off `E`. -/
def classes (E : Set Space) : Submodule ℂ (Lp ℂ 2 (volume : Measure Space)) where
  carrier := {h | ∀ᵐ ξ, ξ ∉ E → h ξ = 0}
  add_mem' {f g} hf hg := by
    filter_upwards [hf,hg,Lp.coeFn_add f g] with ξ h1 h2 h3 hξ
    rw [h3,Pi.add_apply,h1 hξ,h2 hξ,add_zero]
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Space)] with ξ h1 _ using h1
  smul_mem' c f hf := by
    filter_upwards [hf,Lp.coeFn_smul c f] with ξ h1 h2 hξ
    rw [h2,Pi.smul_apply,h1 hξ,smul_zero]

/-- A Borel representative of the class `h` which is zero at every point off the same set `E`. -/
structure Represents (E : Set Space) (h : Lp ℂ 2 (volume : Measure Space)) (f : Space → ℂ) :
    Prop where
  borel : Measurable f
  ae_eq : f =ᵐ[volume] h
  off : ∀ ξ ∉ E, f ξ = 0

/-- A class supported in the Borel set `E` has a Borel representative which is zero off `E`. -/
theorem exists_representative (hE : MeasurableSet E) (h : classes E) :
    ∃ f, Represents E h.val f := by
  obtain ⟨g,hg,he⟩ := exists_measurable_representative
    (Lp.aestronglyMeasurable h.val).aemeasurable.nullMeasurable
  refine ⟨E.indicator g,hg.indicator hE,?_,fun ξ hξ => indicator_of_notMem hξ g⟩
  filter_upwards [he,h.2] with ξ h1 h2
  by_cases hξ : ξ ∈ E
  · rw [indicator_of_mem hξ,h1]
  · rw [indicator_of_notMem hξ,h2 hξ]

namespace Represents

variable {k : Lp ℂ 2 (volume : Measure Space)} {f f' : Space → ℂ}

theorem datum (H : Represents E k f) : Datum E f :=
  ⟨H.borel,H.off,(memLp_congr_ae H.ae_eq).mpr (Lp.memLp k)⟩

theorem norm (H : Represents E k f) : eLpNorm f 2 volume = ‖k‖ₑ := by
  rw [eLpNorm_congr_ae H.ae_eq,Lp.enorm_def]

theorem unique (H : Represents E k f) (H' : Represents E k f') : f =ᵐ[volume] f' :=
  H.ae_eq.trans H'.ae_eq.symm

end Represents

/-- Every datum represents its own class. -/
theorem Datum.represents (d : Datum E h) :
    ∃ hk : d.square.toLp h ∈ classes E, Represents E (⟨_,hk⟩ : classes E).val h :=
  ⟨by filter_upwards [d.square.coeFn_toLp] with ξ h1 hξ using h1.trans (d.off ξ hξ),
    d.borel,d.square.coeFn_toLp.symm,d.off⟩

end Curvature.Aggregation.Spectral
