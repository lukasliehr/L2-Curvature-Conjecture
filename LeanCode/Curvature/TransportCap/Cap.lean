import Curvature.TransportCap.Transform
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Signed and absolute caps

The operators of Definition `st:fm139-1:cap-data` on a measurable space `X` of base points. The
vector `w` is given by its components in an orthonormal frame, and `H` has values in a
finite-dimensional complex space, for instance the component arrays of a tensor type. The
integrand of the signed cap then has the length of the absolute integrand, so that Fubini's
theorem gives the finiteness set, the integrable sections and Borel caps.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.TransportCap

open Angular (Space Sphere σ)

section Power

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The components of `w^{⊗k} ⊗ H`. The tensor power has one index in `Fin 3` for each slot. -/
def power (k : ℕ) (w : Space) (H : W) : PiLp 2 fun _ : Fin k → Fin 3 => W :=
  WithLp.toLp 2 fun i => ((∏ j, w (i j) : ℝ) : ℂ) • H

theorem power_apply (k : ℕ) (w : Space) (H : W) (i : Fin k → Fin 3) :
    power k w H i = ((∏ j, w (i j) : ℝ) : ℂ) • H := rfl

/-- The Hilbert length of `w^{⊗k} ⊗ H`. For `k = 0` it is the length of `H`, also at `w = 0`. -/
theorem power_norm (k : ℕ) (w : Space) (H : W) : ‖power k w H‖ = ‖w‖ ^ k * ‖H‖ := by
  rw [PiLp.norm_eq_of_L2]
  have h (i : Fin k → Fin 3) : ‖power k w H i‖ ^ 2 = (∏ j, w (i j) ^ 2) * ‖H‖ ^ 2 := by
    rw [power_apply,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Finset.prod_pow]
  simp only [h]
  rw [← Finset.sum_mul,← Fintype.sum_pow (fun a => w a ^ 2) k,← EuclideanSpace.real_norm_sq_eq,
    ← pow_mul,mul_comm 2 k,pow_mul,← mul_pow,Real.sqrt_sq (by positivity)]

theorem power_continuous (k : ℕ) :
    Continuous fun z : Space × W => power k z.1 z.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine (Complex.continuous_ofReal.comp (continuous_finsetProd _ fun j _ => ?_)).smul
    continuous_snd
  exact (EuclideanSpace.proj (𝕜 := ℝ) (i j)).continuous.comp continuous_fst

theorem power_add (k : ℕ) (w : Space) (H H' : W) :
    power k w (H + H') = power k w H + power k w H' := by
  ext i
  simp [power_apply,smul_add]

theorem power_smul (k : ℕ) (w : Space) (z : ℂ) (H : W) : power k w (z • H) = z • power k w H := by
  ext i
  simp only [power_apply,PiLp.smul_apply]
  exact smul_comm _ _ _

end Power

section Rectangle

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {A : Set X} {B : Set Y}

/-- A function which is measurable on a measurable set, extended by a constant. -/
theorem extend_measurable [Zero Z] {f : X → Z} (hA : MeasurableSet A)
    (hf : Measurable (A.restrict f)) : Measurable (A.indicator f) := by
  refine measurable_of_restrict_of_restrict_compl hA ?_ ?_
  · rwa [show A.restrict (A.indicator f) = A.restrict f from
      funext fun x => indicator_of_mem x.property f]
  · rw [show Aᶜ.restrict (A.indicator f) = fun _ => 0 from
      funext fun x => indicator_of_notMem x.property f]
    exact measurable_const

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] in
theorem section_indicator [Zero Z] {G : X × Y → Z} {x : X} (hx : x ∈ A) {y : Y} (hy : y ∈ B) :
    (A ×ˢ B).indicator G (x,y) = G (x,y) := indicator_of_mem (mk_mem_prod hx hy) G

/-- Measurability of a section integral of a function given on a rectangle. -/
theorem lintegral_section {ν : Measure Y} [SFinite ν] {G : X × Y → ℝ≥0∞} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hG : Measurable ((A ×ˢ B).restrict G)) :
    Measurable (A.restrict fun x => ∫⁻ y in B, G (x,y) ∂ν) := by
  have h : Measurable fun x => ∫⁻ y in B, (A ×ˢ B).indicator G (x,y) ∂ν :=
    (extend_measurable (hA.prod hB) hG).lintegral_prod_right'
  have he : A.restrict (fun x => ∫⁻ y in B, G (x,y) ∂ν) =
      A.restrict fun x => ∫⁻ y in B, (A ×ˢ B).indicator G (x,y) ∂ν :=
    funext fun x => setLIntegral_congr_fun hB fun y hy => (section_indicator x.property hy).symm
  rw [he]
  exact h.comp measurable_subtype_coe

theorem integral_section {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {ν : Measure Y} [SFinite ν]
    {G : X × Y → E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hG : Measurable ((A ×ˢ B).restrict G)) :
    Measurable (A.restrict fun x => ∫ y in B, G (x,y) ∂ν) := by
  have h : Measurable fun x => ∫ y in B, (A ×ˢ B).indicator G (x,y) ∂ν :=
    ((extend_measurable (hA.prod hB) hG).stronglyMeasurable.integral_prod_right'
      (ν := ν.restrict B)).measurable
  have he : A.restrict (fun x => ∫ y in B, G (x,y) ∂ν) =
      A.restrict fun x => ∫ y in B, (A ×ˢ B).indicator G (x,y) ∂ν :=
    funext fun x => setIntegral_congr_fun hB fun y hy => (section_indicator x.property hy).symm
  rw [he]
  exact h.comp measurable_subtype_coe

/-- The sections of a function which is measurable on a rectangle. -/
theorem measurable_section {G : X × Y → Z} (hG : Measurable ((A ×ˢ B).restrict G)) {x : X}
    (hx : x ∈ A) : Measurable (B.restrict fun y => G (x,y)) :=
  hG.comp (f := fun y : B => (⟨(x,y.val),mk_mem_prod hx y.property⟩ : ↥(A ×ˢ B)))
    ((measurable_const.prodMk measurable_subtype_coe).subtype_mk)

end Rectangle

/-- The phase and the components of the spatial vector on `A × S²` and `A × B_ν`. -/
structure Operator {X : Type*} [MeasurableSpace X] (A : Set X) extends Datum where
  K : ℝ
  one_le_K : 1 ≤ K
  u : X → Sphere → ℝ
  w : X → Sphere → Space
  borel_A : MeasurableSet A
  borel_u : Measurable ((A ×ˢ univ).restrict (Function.uncurry u))
  borel_w : Measurable ((A ×ˢ toDatum.cap).restrict (Function.uncurry w))
  bound_w : ∀ x ∈ A, ∀ ω ∈ toDatum.cap, ‖w x ω‖ ≤ K * c

namespace Operator

variable {X W : Type*} [MeasurableSpace X] {A : Set X} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (o : Operator A) (a : ℤ) (k : ℕ) (H : X → Sphere → W)

/-- The integrand `η_ν (w^{⊗k} ⊗ H) F_a(u,ω)` of the signed cap. -/
def integrand (x : X) (ω : Sphere) : PiLp 2 fun _ : Fin k → Fin 3 => W :=
  ((o.η ω : ℂ) * o.F a ω (o.u x ω)) • power k (o.w x ω) (H x ω)

/-- The integrand `η_ν |w|^k |H| |F_a(u,ω)|` of the absolute cap. -/
def size (x : X) (ω : Sphere) : ℝ≥0∞ :=
  ENNReal.ofReal (o.η ω) * ‖o.w x ω‖ₑ ^ k * ‖H x ω‖ₑ * ‖o.F a ω (o.u x ω)‖ₑ

/-- The signed cap `A_ν^k[H]`. It is zero where the absolute cap is infinite. -/
def signed (x : X) : PiLp 2 fun _ : Fin k → Fin 3 => W := ∫ ω in o.cap, o.integrand a k H x ω ∂σ

/-- The absolute cap `𝔄_ν^k[H]`. -/
def absolute (x : X) : ℝ≥0∞ := ∫⁻ ω in o.cap, o.size a k H x ω ∂σ

/-- The fields which are Borel on `A × B_ν`. -/
def Borel {Z : Type*} [MeasurableSpace Z] (o : Operator A) (H : X → Sphere → Z) : Prop :=
  Measurable ((A ×ˢ o.cap).restrict (Function.uncurry H))

variable {o a k H}

/-- The Hilbert length of the signed integrand is the absolute integrand. -/
theorem integrand_norm (x : X) (ω : Sphere) : ‖o.integrand a k H x ω‖ₑ = o.size a k H x ω := by
  have h : ‖power k (o.w x ω) (H x ω)‖ₑ = ‖o.w x ω‖ₑ ^ k * ‖H x ω‖ₑ := by
    rw [← ofReal_norm,power_norm,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,ofReal_norm]
  rw [integrand,enorm_smul,enorm_mul,h,size,← ofReal_norm (o.η ω : ℂ),Complex.norm_real,
    Real.norm_of_nonneg (o.mem_η ω).1]
  ring

attribute [local irreducible] Datum.F

theorem borel_phase (o : Operator A) :
    Measurable ((A ×ˢ o.cap).restrict fun z => o.F a z.2 (o.u z.1 z.2)) := by
  have hu : Measurable ((A ×ˢ o.cap).restrict (Function.uncurry o.u)) :=
    o.borel_u.comp (measurable_inclusion (prod_mono subset_rfl (subset_univ _)))
  exact (o.F_borel a).comp ((measurable_snd.comp measurable_subtype_coe).prodMk hu)

variable [FiniteDimensional ℂ W] [MeasurableSpace W] [BorelSpace W]

section Borel

omit [NormedSpace ℂ W] [FiniteDimensional ℂ W] [BorelSpace W] in
theorem size_borel [OpensMeasurableSpace W] (hH : o.Borel H) :
    Measurable ((A ×ˢ o.cap).restrict (Function.uncurry (o.size a k H))) :=
  ((((o.borel_η.comp measurable_snd).comp measurable_subtype_coe).ennreal_ofReal.mul
    (o.borel_w.enorm.pow_const k)).mul (Measurable.enorm hH)).mul o.borel_phase.enorm

theorem integrand_borel (hH : o.Borel H) :
    Measurable ((A ×ˢ o.cap).restrict (Function.uncurry (o.integrand a k H))) := by
  letI := FiniteDimensional.proper_rclike ℂ W
  have h₁ : Measurable ((A ×ˢ o.cap).restrict fun z =>
      (o.η z.2 : ℂ) * o.F a z.2 (o.u z.1 z.2)) :=
    ((Complex.measurable_ofReal.comp o.borel_η).comp
      (measurable_snd.comp measurable_subtype_coe)).mul o.borel_phase
  have h₂ : Measurable ((A ×ˢ o.cap).restrict fun z => power k (o.w z.1 z.2) (H z.1 z.2)) :=
    (power_continuous (W := W) k).measurable.comp (o.borel_w.prodMk hH)
  exact h₁.smul h₂

omit [NormedSpace ℂ W] [FiniteDimensional ℂ W] [BorelSpace W] in
/-- The absolute cap is a Borel function on `A`. -/
theorem absolute_borel [OpensMeasurableSpace W] (hH : o.Borel H) :
    Measurable (A.restrict (o.absolute a k H)) :=
  lintegral_section o.borel_A o.cap_measurable (size_borel hH)

omit [NormedSpace ℂ W] [FiniteDimensional ℂ W] [BorelSpace W] in
/-- The points of absolute convergence form a Borel subset of `A`. -/
theorem finite_borel [OpensMeasurableSpace W] (hH : o.Borel H) :
    MeasurableSet {x | x ∈ A ∧ o.absolute a k H x < ⊤} := by
  have h : MeasurableSet {x : A | o.absolute a k H x.val < ⊤} :=
    measurableSet_lt (absolute_borel hH) measurable_const
  convert o.borel_A.subtype_image h using 1
  ext x
  simp [and_comm]

/-- The components of the signed cap are Borel on `A`. -/
theorem signed_borel (hH : o.Borel H) : Measurable (A.restrict (o.signed a k H)) := by
  letI := FiniteDimensional.proper_rclike ℂ W
  exact integral_section o.borel_A o.cap_measurable (integrand_borel hH)

theorem integrand_section (hH : o.Borel H) {x : X} (hx : x ∈ A) :
    AEStronglyMeasurable (o.integrand a k H x) (σ.restrict o.cap) := by
  letI := FiniteDimensional.proper_rclike ℂ W
  exact (aemeasurable_restrict_of_measurable_subtype o.cap_measurable
    (measurable_section (integrand_borel hH) hx)).aestronglyMeasurable

/-- The angular sections are integrable exactly at the points of absolute convergence. -/
theorem integrable_iff (hH : o.Borel H) {x : X} (hx : x ∈ A) :
    IntegrableOn (o.integrand a k H x) o.cap σ ↔ o.absolute a k H x < ⊤ := by
  rw [IntegrableOn,Integrable,and_iff_right (integrand_section hH hx),hasFiniteIntegral_iff_enorm]
  simp only [integrand_norm]
  rfl

end Borel

omit [FiniteDimensional ℂ W] [MeasurableSpace W] [BorelSpace W] in
/-- The signed cap is zero where the absolute cap is infinite. -/
theorem signed_infinite {x : X} (hx : o.absolute a k H x = ⊤) : o.signed a k H x = 0 := by
  refine integral_undef fun h => ?_
  have := hasFiniteIntegral_iff_enorm.mp h.2
  simp only [integrand_norm] at this
  exact this.ne hx

omit [FiniteDimensional ℂ W] [MeasurableSpace W] [BorelSpace W] in
theorem signed_le (x : X) : ‖o.signed a k H x‖ₑ ≤ o.absolute a k H x := by
  refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
  simp only [integrand_norm]
  rfl

end Operator
end Curvature.TransportCap
