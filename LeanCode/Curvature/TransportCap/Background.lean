import Curvature.Angular.Frequency
import Curvature.AngularCutoff.Arcs
import Curvature.AngularCutoff.Integral
import Curvature.AngularCutoff.Interval
import Curvature.AngularCutoff.Tensors
import Curvature.TransportCap.Background.Volume
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Background for the cap estimates

Remark `st:a17-transport-cap:background`, items (1), (2), (4), (7) and (8). Item (3) is
`AngularCutoff.Integral`, item (5) is `AngularCutoff.Tensors.regularized`, and item (6) is
`TransportCap.Background.chart_volume` in the imported module.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real RealInnerProductSpace Topology
noncomputable section

namespace Curvature.TransportCap.Background

/-- Item (1), the positive Fourier integral of a function in `L¹ ∩ L²`. -/
theorem transform (m : ℕ) {a : EuclideanSpace ℝ (Fin m) → ℂ} (h₁ : Integrable a)
    (h₂ : MemLp a 2) :
    let F := fun s => ∫ l, Complex.exp (Complex.I * (⟪l,s⟫ : ℝ)) * a l
    (∀ s, Integrable fun l => Complex.exp (Complex.I * (⟪l,s⟫ : ℝ)) * a l) ∧ Continuous F ∧
    F =ᵐ[volume] Angular.Frequency.transform ⟨1,.inr rfl⟩ (h₂.toLp a) ∧
    eLpNorm F 2 volume = ENNReal.ofReal ((2 * π) ^ ((m:ℝ) / 2)) * eLpNorm a 2 volume ∧
    (∀ s, ‖F s‖ ≤ ∫ l, ‖a l‖) ∧ ⨆ s, ‖F s‖ₑ ≤ eLpNorm a 1 volume := by
  intro F
  obtain ⟨hi,hc,hb,-⟩ := Angular.Frequency.representative_bound ⟨1,.inr rfl⟩ h₁
  have hk (s l : EuclideanSpace ℝ (Fin m)) : Complex.exp (Complex.I * (⟪l,s⟫ : ℝ)) * a l =
      Sobolev.kernel 1 l s • a l := by
    rw [Sobolev.kernel,one_mul,mul_comm Complex.I]
    rfl
  have hF : F = Angular.Frequency.representative ⟨1,.inr rfl⟩ a :=
    funext fun s => integral_congr_ae (.of_forall (hk s))
  have he := Angular.Frequency.integral_plancherel ⟨1,.inr rfl⟩ h₁ h₂
  have hn : ∀ s, ‖F s‖ ≤ ∫ l, ‖a l‖ := fun s => by
    rw [← lpNorm_one_eq_integral_norm h₁.1]
    exact hF ▸ hb s
  refine ⟨fun s => (hi s).congr (.of_forall fun l => (hk s l).symm),hF ▸ hc,hF ▸ he.symm,?_,hn,
    iSup_le fun s => ?_⟩
  · have hl := Angular.Frequency.transform_norm ⟨1,.inr rfl⟩ (h₂.toLp a)
    rw [finrank_euclideanSpace_fin,Lp.norm_toLp] at hl
    rw [hF,← eLpNorm_congr_ae he,← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),← Lp.norm_def,hl,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal h₂.eLpNorm_ne_top]
  · rw [eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm h₁,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hn s)

/-- Item (1), the modulus of the exponential. -/
theorem phase (r : ℝ) : ‖Complex.exp (Complex.I * r)‖ = 1 := Complex.norm_exp_I_mul_ofReal r

section Measure

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [NormedAddCommGroup E]

/-- Item (2), product sigma-algebras and s-finite measures. -/
theorem products : (∀ {A B : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
      [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B],
      SecondCountableTopologyEither A B → BorelSpace (A × B)) ∧
    (SFinite μ ↔ ∃ m : ℕ → Measure X, (∀ n, IsFiniteMeasure (m n)) ∧ μ = Measure.sum m) ∧
    (SigmaFinite μ → SFinite μ) :=
  ⟨fun _ => inferInstance,⟨fun h => h.out',fun h => ⟨h⟩⟩,fun _ => inferInstance⟩

/-- Item (2), Tonelli in both orders and measurability of the inner integral. -/
theorem tonelli [SFinite ν] :
    (∀ {h : X × Y → ℝ≥0∞}, AEMeasurable h (μ.prod ν) →
      ∫⁻ z, h z ∂μ.prod ν = ∫⁻ x, ∫⁻ y, h (x,y) ∂ν ∂μ) ∧
    (∀ {h : X × Y → ℝ≥0∞}, SFinite μ → AEMeasurable h (μ.prod ν) →
      ∫⁻ z, h z ∂μ.prod ν = ∫⁻ y, ∫⁻ x, h (x,y) ∂μ ∂ν) ∧
    ∀ {h : X × Y → ℝ≥0∞}, Measurable h → Measurable fun x => ∫⁻ y, h (x,y) ∂ν :=
  ⟨fun hh => lintegral_prod _ hh,fun _ hh => lintegral_prod_symm _ hh,
    fun hh => hh.lintegral_prod_right'⟩

/-- Item (2), Fubini in both orders. The target may be incomplete. -/
theorem fubini [NormedSpace ℝ E] [SFinite μ] [SFinite ν] {H : X × Y → E}
    (hm : AEStronglyMeasurable H (μ.prod ν)) (hH : ∫⁻ z, ‖H z‖ₑ ∂μ.prod ν < ⊤) :
    ∫ z, H z ∂μ.prod ν = ∫ x, ∫ y, H (x,y) ∂ν ∂μ ∧
    ∫ z, H z ∂μ.prod ν = ∫ y, ∫ x, H (x,y) ∂μ ∂ν :=
  ⟨integral_prod H ⟨hm,hH⟩,integral_prod_symm H ⟨hm,hH⟩⟩

/-- Item (2), measurability of section integrals and the two zero conventions. -/
theorem sections [NormedSpace ℝ E] [SFinite ν] {H : X × Y → E} :
    (StronglyMeasurable H → StronglyMeasurable fun x => ∫ y, H (x,y) ∂ν) ∧
    (∀ x, ¬ Integrable (fun y => H (x,y)) ν → ∫ y, H (x,y) ∂ν = 0) ∧
    (¬ CompleteSpace E → ∀ x, ∫ y, H (x,y) ∂ν = 0) :=
  ⟨fun h => h.integral_prod_right',fun _ h => integral_undef h,
    fun h _ => integral_of_not_completeSpace h⟩

/-- Item (2), measurability in a finite-dimensional Borel fibre. -/
theorem fibres [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SFinite ν] : SecondCountableTopology E ∧
    (∀ f : X → E, Measurable f ↔ StronglyMeasurable f) ∧
    ∀ {H : X × Y → E}, Measurable H → Measurable fun x => ∫ y, H (x,y) ∂ν := by
  obtain ⟨_,_⟩ := AngularCutoff.Integral.fibre ℝ (E := E)
  exact ⟨inferInstance,fun _ => ⟨fun h => h.stronglyMeasurable,fun h => h.measurable⟩,
    fun h => h.stronglyMeasurable.integral_prod_right'.measurable⟩

/-- Item (2), monotone and dominated convergence. -/
theorem convergence [NormedSpace ℝ E] :
    (∀ {h : ℕ → X → ℝ≥0∞}, (∀ j, Measurable (h j)) → (∀ j x, h j x ≤ h (j + 1) x) →
      ∫⁻ x, ⨆ j, h j x ∂μ = ⨆ j, ∫⁻ x, h j x ∂μ) ∧
    ∀ {F : ℕ → X → E} {G : X → E} {B : X → ℝ}, (∀ j, AEStronglyMeasurable (F j) μ) →
      (∀ᵐ x ∂μ, Tendsto (fun j => F j x) atTop (𝓝 (G x))) → Integrable B μ →
      (∀ j, ∀ᵐ x ∂μ, ‖F j x‖ ≤ B x) →
      Tendsto (fun j => ∫ x, F j x ∂μ) atTop (𝓝 (∫ x, G x ∂μ)) :=
  ⟨fun hm h => lintegral_iSup hm (monotone_nat_of_le_succ h),
    fun hm h hB hb => tendsto_integral_of_dominated_convergence _ hm hB hb h⟩

/-- Item (2), sums as integrals for the counting measure, and Tonelli for them. -/
theorem counting {ι : Type*} [Countable ι] :
    (letI : MeasurableSpace ι := ⊤; ∀ f : ι → ℝ≥0∞, ∫⁻ i, f i ∂Measure.count = ∑' i, f i) ∧
    ∀ {f : ι → X → ℝ≥0∞}, (∀ i, Measurable (f i)) →
      ∫⁻ x, ∑' i, f i x ∂μ = ∑' i, ∫⁻ x, f i x ∂μ :=
  ⟨by letI : MeasurableSpace ι := ⊤; exact fun f => lintegral_count f,
    fun h => lintegral_tsum fun i => (h i).aemeasurable⟩

/-- Item (2), completeness of the Lebesgue spaces. -/
theorem complete [CompleteSpace E] (μ : Measure X) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    CompleteSpace (Lp E q μ) := inferInstance

end Measure

section Calculus

/-- Item (4), the product and chain rules. -/
theorem derivatives {f g : ℝ → ℝ} {A B x : ℝ} (hg : HasDerivAt g B x) :
    (HasDerivAt f A x → HasDerivAt (f * g) (A * g x + f x * B) x) ∧
    (HasDerivAt f A (g x) → HasDerivAt (f ∘ g) (A * B) x) :=
  ⟨fun hf => hf.mul hg,fun hf => hf.comp x hg⟩

/-- Item (4), the first two derivatives of a natural power. -/
theorem powers (p : ℕ) (s : ℝ) : HasDerivAt (fun x => x ^ p) (p * s ^ (p - 1)) s ∧
    (p = 0 → (p : ℝ) * s ^ (p - 1) = 0) ∧
    iteratedDeriv 2 (fun x : ℝ => x ^ p) s = (p.descFactorial 2 : ℝ) * s ^ (p - 2) ∧
    p.descFactorial 2 = (p - 1) * p ∧ (p ≤ 1 → iteratedDeriv 2 (fun x : ℝ => x ^ p) s = 0) ∧
    (2 ≤ p → iteratedDeriv 2 (fun x : ℝ => x ^ p) s = p * (p - 1) * s ^ (p - 2)) := by
  have h : iteratedDeriv 2 (fun x : ℝ => x ^ p) s = _ := iteratedDeriv_pow p 2
  have hd : p.descFactorial 2 = (p - 1) * p := by
    rw [Nat.descFactorial_succ,Nat.descFactorial_one]
  refine ⟨hasDerivAt_pow p s,fun hp => by simp [hp],h,hd,fun hp => ?_,fun hp => ?_⟩
  · rw [h,hd]
    interval_cases p <;> simp
  · rw [h,hd,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one,mul_comm ((p:ℝ) - 1)]

/-- Item (4), Jordan's inequality. -/
theorem jordan {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ π / 2) : 2 / π * r ≤ Real.sin r :=
  Real.mul_le_sin h₀ h₁

end Calculus

/-- Item (7), the area of a chord cap. -/
theorem cap (ν : Angular.Sphere) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 2) :
    Angular.σ {w : Angular.Sphere | ‖w.val - ν.val‖ ≤ r} = ENNReal.ofReal (π * r ^ 2) := by
  have h := AngularCutoff.Arcs.cap_area ν hr.1
  rw [min_eq_left (by nlinarith [hr.1,hr.2])] at h
  exact h

section Limits

variable {X : Type*} [MeasurableSpace X]

/-- Item (8), limits and tuples of measurable functions. -/
theorem limits {d : ℕ} :
    (∀ {f : ℕ → X → EuclideanSpace ℝ (Fin d)} {g : X → EuclideanSpace ℝ (Fin d)},
      (∀ j, Measurable (f j)) → (∀ x, Tendsto (fun j => f j x) atTop (𝓝 (g x))) → Measurable g) ∧
    (∀ {ι : Type*} [Finite ι] {f : ι → X → ℝ}, (∀ i, Measurable (f i)) →
      Measurable fun x i => f i x) ∧ ∀ {ι : Type*} [Finite ι], BorelSpace (ι → ℝ) :=
  ⟨fun hf h => measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr h),
    fun h => measurable_pi_lambda _ h,Pi.borelSpace⟩

/-- Item (8), continuous functions of measurable functions. -/
theorem compositions {Z W : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] :
    (∀ {ι : Type*} [Finite ι] {F : (ι → ℝ) → Z} {f : ι → X → ℝ}, Continuous F →
      (∀ i, Measurable (f i)) → Measurable fun x => F fun i => f i x) ∧
    (∀ {F : ℝ × ℝ → Z} {f g : X → ℝ}, Continuous F → Measurable f → Measurable g →
      Measurable fun x => F (f x,g x)) ∧
    ∀ {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace W]
      {u : Z → Y} {h : Y → W}, Continuous u → Measurable h → Measurable (h ∘ u) :=
  ⟨fun hF hf => hF.measurable.comp (measurable_pi_lambda _ hf),
    fun hF hf hg => hF.measurable.comp (hf.prodMk hg),fun hu hh => hh.comp hu.measurable⟩

end Limits

end Curvature.TransportCap.Background
