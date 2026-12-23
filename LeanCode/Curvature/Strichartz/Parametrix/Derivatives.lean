import Curvature.Strichartz.Parametrix.Hypotheses

/-!
# Derivatives of the parametrix

Lemma `st:strichartz-energy-bridge:derivatives`. For a smooth phase, a smooth real amplitude and a
function with one finite moment, the derivative along a vector is
`v(A_a f) = i A_{v(u)a}(λf) + A_{v(a)} f`. Applied twice this gives the first and second frame
derivatives of `Sf`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strichartz

open Angular (Sphere)
open Initial.Differentiate (unit)
open Restart.Completed.Annular (integrand phaseIntegral chartIntegrand LocallyExtends
  lower_moments smoothScalar_iff)
open Sobolev (Domain)

section Chart

variable {E H X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace X] {I : ModelWithCorners ℝ E H} [ChartedSpace H X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : X → F} {p : X}

/-- The derivative in the chart centred at the point. -/
theorem chart_derivative (h : MDifferentiableAt I 𝓘(ℝ,F) φ p) :
    HasFDerivWithinAt (φ ∘ (extChartAt I p).symm) (mvfderiv I φ p) (extChartAt I p).target
      (extChartAt I p p) :=
  HasFDerivWithinAt.mono h.hasMFDerivAt.2 (extChartAt_target_subset_range p)

/-- A derivative in the chart centred at the point is the derivative on the manifold. -/
theorem of_chart_derivative {L : E →L[ℝ] F} (h : HasFDerivWithinAt (φ ∘ (extChartAt I p).symm) L
    (extChartAt I p).target (extChartAt I p p)) :
    MDifferentiableAt I 𝓘(ℝ,F) φ p ∧ mvfderiv I φ p = L := by
  have hc : ContinuousAt φ p := by
    have h₁ : Tendsto (extChartAt I p) (𝓝 p) (𝓝[(extChartAt I p).target] extChartAt I p p) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuousAt_extChartAt p,
        eventually_of_mem (extChartAt_source_mem_nhds p) fun z hz => (extChartAt I p).map_source hz⟩
    have h₂ : Tendsto ((φ ∘ (extChartAt I p).symm) ∘ extChartAt I p) (𝓝 p) (𝓝 (φ p)) := by
      have h₃ := h.continuousWithinAt.tendsto.comp h₁
      rwa [Function.comp_apply (f := φ),extChartAt_to_inv] at h₃
    refine h₂.congr' (eventually_of_mem (extChartAt_source_mem_nhds (I := I) p) fun z hz => ?_)
    exact congrArg φ ((extChartAt I p).left_inv hz)
  have hm : HasMFDerivAt I 𝓘(ℝ,F) φ p L :=
    ⟨hc,h.mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin p)⟩
  exact ⟨hm.mdifferentiableAt,hm.mfderiv⟩

end Chart

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {f : Domain 3 → ℂ}

section Operator

variable {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    {u a : X × Sphere → ℝ}

/-- The operator `A_a` with a real amplitude. -/
def operator (u a : X × Sphere → ℝ) (f : Domain 3 → ℂ) : X → ℂ :=
  phaseIntegral u (fun w => (a w : ℂ)) f

omit [FiniteDimensional ℝ E] [IsManifold I ∞ X] in
theorem complex_extends (ha : SmoothScalar (I.prod (𝓡 2)) a) :
    LocallyExtends (I.prod (𝓡 2)) ∞ fun w => (a w : ℂ) := by
  intro p q hp
  obtain ⟨τ,D,hD,hm,hs,he⟩ := smoothScalar_iff.mp ha p q hp
  exact ⟨fun y => (τ y : ℂ),D,hD,hm,Complex.ofRealCLM.contDiff.comp_contDiffOn hs,
    fun y hy => congrArg Complex.ofReal (he hy)⟩

omit [FiniteDimensional ℝ E] in
/-- The derivative of the integrand in the chart. -/
theorem integrand_derivative (hu : SmoothScalar (I.prod (𝓡 2)) u)
    (ha : SmoothScalar (I.prod (𝓡 2)) a) (p : X) (v : TangentSpace I p) (ξ : Domain 3) :
    fderivWithin ℝ (chartIntegrand I u (fun w => (a w : ℂ)) f p ξ) (extChartAt I p).target
        (extChartAt I p p) v =
      Complex.I * integrand u (fun w => ((mvfderiv I (fun q => u (q,w.2)) p v * a w : ℝ) : ℂ))
          (radialPower 1 f) p ξ +
        integrand u (fun w => ((mvfderiv I (fun q => a (q,w.2)) p v : ℝ) : ℂ)) f p ξ := by
  haveI : IsManifold I 1 X := .of_le (n := ∞) (by simp)
  have hT : UniqueDiffWithinAt ℝ (extChartAt I p).target (extChartAt I p p) :=
    uniqueDiffOn_extChartAt_target p _ (mem_extChartAt_target p)
  by_cases hξ : ξ = 0
  · have hz : chartIntegrand I u (fun w => (a w : ℂ)) f p ξ = fun _ => 0 := by
      funext y
      rw [chartIntegrand,integrand,if_pos hξ]
    rw [hz,fderivWithin_const_apply,integrand,if_pos hξ,integrand,if_pos hξ]
    simp
  have hU := chart_derivative ((hu.fixed (unit ξ)).mdifferentiable p)
  have hA := chart_derivative ((ha.fixed (unit ξ)).mdifferentiable p)
  have h₁ := (Complex.ofRealCLM.hasFDerivAt.comp_hasFDerivWithinAt _ hU).const_mul
    (Complex.I * (‖ξ‖:ℂ))
  have h₂ := Complex.ofRealCLM.hasFDerivAt.comp_hasFDerivWithinAt _ hA
  have h₃ := (h₁.cexp.mul h₂).mul_const (f ξ)
  have h₄ : HasFDerivWithinAt (chartIntegrand I u (fun w => (a w : ℂ)) f p ξ) _
      (extChartAt I p).target (extChartAt I p p) :=
    h₃.congr_of_eventuallyEq (.of_forall fun y => if_neg hξ) (if_neg hξ)
  refine (DFunLike.congr_fun (h₄.fderivWithin hT) v).trans ?_
  rw [integrand,if_neg hξ,integrand,if_neg hξ,radialPower]
  change f ξ * (Complex.exp (Complex.I * (‖ξ‖:ℂ) * (u ((extChartAt I p).symm (extChartAt I p p),
      unit ξ) : ℂ)) * ((mvfderiv I (fun q => a (q,unit ξ)) p v : ℝ) : ℂ) +
    (a ((extChartAt I p).symm (extChartAt I p p),unit ξ) : ℂ) * (Complex.exp (Complex.I *
      (‖ξ‖:ℂ) * (u ((extChartAt I p).symm (extChartAt I p p),unit ξ) : ℂ)) * (Complex.I * (‖ξ‖:ℂ) *
        ((mvfderiv I (fun q => u (q,unit ξ)) p v : ℝ) : ℂ)))) = _
  rw [extChartAt_to_inv]
  push_cast
  ring

variable (hu : SmoothScalar (I.prod (𝓡 2)) u)
include hu

omit [FiniteDimensional ℝ E] in
theorem smooth_integrable {b : X × Sphere → ℝ} (hb : SmoothScalar (I.prod (𝓡 2)) b)
    (hf : Integrable f) (p : X) : Integrable (integrand u (fun w => (b w : ℂ)) f p) := by
  haveI : IsManifold I 1 X := .of_le (n := ∞) (by simp)
  have h (φ : X × Sphere → ℝ) (hφ : SmoothScalar (I.prod (𝓡 2)) φ) :
      Continuous fun θ : Sphere => φ (p,θ) :=
    hφ.mdifferentiable.continuous.comp (continuous_const.prodMk continuous_id)
  exact integrand_integrable (h u hu) (Complex.continuous_ofReal.comp (h b hb)) hf

variable (ha : SmoothScalar (I.prod (𝓡 2)) a)
include ha

/-- The derivative of `A_a f` along a vector, for a function with one finite moment. -/
theorem operator_derivative (hf : Integrable (fun ξ => (1 + ‖ξ‖) ^ 1 • f ξ) volume) (p : X)
    (v : TangentSpace I p)
    (hi : Integrable (integrand u (fun w => ((mvfderiv I (fun q => u (q,w.2)) p v * a w : ℝ) : ℂ))
      (radialPower 1 f) p))
    (hj : Integrable (integrand u (fun w => ((mvfderiv I (fun q => a (q,w.2)) p v : ℝ) : ℂ))
      f p)) :
    MDifferentiableAt I 𝓘(ℝ,ℂ) (operator u a f) p ∧ mvfderiv I (operator u a f) p v =
      Complex.I * phaseIntegral u
          (fun w => ((mvfderiv I (fun q => u (q,w.2)) p v * a w : ℝ) : ℂ)) (radialPower 1 f) p +
        phaseIntegral u (fun w => ((mvfderiv I (fun q => a (q,w.2)) p v : ℝ) : ℂ)) f p := by
  haveI : IsManifold I 1 X := .of_le (n := ∞) (by simp)
  have hy := mem_extChartAt_target (I := I) p
  have hT : UniqueDiffWithinAt ℝ (extChartAt I p).target (extChartAt I p p) :=
    uniqueDiffOn_extChartAt_target p _ hy
  obtain ⟨he,hd⟩ := Restart.Completed.Annular.parametric (smoothScalar_iff.mp hu)
    (complex_extends ha) (m := 1) hf
  obtain ⟨τ,D,hD,hm,hs,ht⟩ := he p p (mem_extChartAt_source p)
  have hw : DifferentiableWithinAt ℝ (operator u a f ∘ (extChartAt I p).symm)
      (extChartAt I p).target (extChartAt I p p) := by
    have h₁ : DifferentiableAt ℝ τ (extChartAt I p p) :=
      (hs.contDiffAt (hD.mem_nhds hm)).differentiableAt (by norm_num)
    refine h₁.differentiableWithinAt.congr_of_eventuallyEq ?_ (ht ⟨hy,hm⟩).symm
    exact eventually_of_mem (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (hD.mem_nhds hm))) fun y hy => (ht hy).symm
  obtain ⟨h₁,h₂⟩ := of_chart_derivative hw.hasFDerivWithinAt
  refine ⟨h₁,?_⟩
  obtain ⟨hI,hE⟩ := hd p _ hy 1 le_rfl
  have h₃ := congrArg (fun L => L fun _ : Fin 1 => (v : E)) hE
  rw [ContinuousMultilinearMap.integral_apply hI,iteratedFDerivWithin_one_apply hT] at h₃
  rw [h₂]
  refine h₃.trans ((integral_congr_ae (.of_forall fun ξ => ?_)).trans
    ((integral_add (hi.const_mul Complex.I) hj).trans (congrArg (· + _) (integral_const_mul _ _))))
  exact (iteratedFDerivWithin_one_apply hT _).trans (integrand_derivative hu ha p v ξ)

end Operator

section Moments

theorem moment_zero {m : ℕ} (hf : Integrable (fun ξ => (1 + ‖ξ‖) ^ m • f ξ) volume) :
    Integrable f := by simpa using lower_moments hf 0 (by simp)

theorem radialPower_aestronglyMeasurable (hf : AEStronglyMeasurable f volume) (m : ℕ) :
    AEStronglyMeasurable (radialPower m f) volume :=
  ((Complex.continuous_ofReal.comp continuous_norm).pow m).aestronglyMeasurable.mul hf

/-- Powers of the frequency use up moments. -/
theorem radialPower_moment {m k : ℕ}
    (hf : Integrable (fun ξ => (1 + ‖ξ‖) ^ (m + k) • f ξ) volume) :
    Integrable (fun ξ => (1 + ‖ξ‖) ^ m • radialPower k f ξ) volume := by
  have hc : Continuous fun ξ : Domain 3 => (1 + ‖ξ‖) ^ m := by fun_prop
  refine hf.norm.mono' (hc.aestronglyMeasurable.smul
    (radialPower_aestronglyMeasurable (moment_zero hf).1 k)) (.of_forall fun ξ => ?_)
  rw [radialPower,norm_smul,norm_mul,norm_pow,norm_pow,Complex.norm_real,norm_norm,norm_smul,
    norm_pow,Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖ξ‖),pow_add,mul_assoc]
  gcongr
  linarith

theorem radialPower_radialPower (m k : ℕ) :
    radialPower m (radialPower k f) = radialPower (m + k) f := by
  funext ξ
  rw [radialPower,radialPower,radialPower,pow_add,mul_assoc]

/-- The negative powers of the frequency, zero at the origin. -/
def inversePower (m : ℕ) (f : Domain 3 → ℂ) (ξ : Domain 3) : ℂ := ((‖ξ‖:ℂ) ^ m)⁻¹ * f ξ

theorem radialPower_inversePower (m k : ℕ) (f : Domain 3 → ℂ) :
    radialPower m (inversePower (m + k) f) =ᵐ[volume] inversePower k f := by
  filter_upwards [Measure.ae_ne volume (0 : Domain 3)] with ξ hξ
  have hz : (‖ξ‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
  rw [radialPower,inversePower,inversePower,pow_add]
  field_simp

/-- The negative powers preserve the class of annular functions. -/
theorem inversePower_annular (h : Annular f) (m : ℕ) : Annular (inversePower m f) := by
  obtain ⟨r₁,r₂,h₁,h₂,hA⟩ := h.support
  let χ : Domain 3 → ℂ := {ξ : Domain 3 | r₁ ≤ ‖ξ‖}.indicator fun ξ => ((‖ξ‖:ℂ) ^ m)⁻¹
  have hc : Measurable fun ξ : Domain 3 => ((‖ξ‖:ℂ) ^ m)⁻¹ :=
    ((Complex.continuous_ofReal.comp continuous_norm).pow m).measurable.inv
  have hχ : ∀ ξ, ‖χ ξ‖ ≤ (r₁ ^ m)⁻¹ := by
    intro ξ
    by_cases hξ : r₁ ≤ ‖ξ‖
    · rw [show χ ξ = ((‖ξ‖:ℂ) ^ m)⁻¹ from indicator_of_mem (s := {ξ : Domain 3 | r₁ ≤ ‖ξ‖}) hξ _,
        norm_inv,norm_pow,Complex.norm_real,norm_norm]
      exact inv_anti₀ (pow_pos h₁ m) (pow_le_pow_left₀ h₁.le hξ m)
    · rw [show χ ξ = 0 from indicator_of_notMem (s := {ξ : Domain 3 | r₁ ≤ ‖ξ‖}) hξ _,norm_zero]
      positivity
  refine (h.mul (hc.indicator (measurableSet_le measurable_const
    measurable_norm)).aestronglyMeasurable hχ).congr ?_
  filter_upwards [hA] with ξ hξ
  by_cases hr : r₁ ≤ ‖ξ‖
  · exact congrArg (· * f ξ) (indicator_of_mem (s := {ξ : Domain 3 | r₁ ≤ ‖ξ‖}) hr _)
  · rw [inversePower,hξ fun h => hr h.1,mul_zero,mul_zero]

end Moments

section Frame

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} (C : Connection.Setting I g t) {u b : M × Sphere → ℝ}
    (hu : SmoothScalar (I.prod (𝓡 2)) u)
include hu

/-- The frame derivatives of the operator `A_b`. -/
theorem partialD_operator (hb : SmoothScalar (I.prod (𝓡 2)) b)
    (hf : Integrable (fun ξ => (1 + ‖ξ‖) ^ 1 • f ξ) volume) (α : Fin 4) (p : M) :
    MDifferentiableAt I 𝓘(ℝ,ℂ) (operator u b f) p ∧
      partialD C (operator u b f) α p =
        Complex.I * operator u (fun z => frameD C u α z * b z) (radialPower 1 f) p +
          operator u (frameD C b α) f p := by
  have h₁ : Integrable (radialPower 1 f) :=
    moment_zero (m := 0) (radialPower_moment (m := 0) (k := 1) hf)
  exact operator_derivative hu hb hf p (C.e α p)
    (smooth_integrable hu ((frameD_smooth C hu α).mul hb) h₁ p)
    (smooth_integrable hu (frameD_smooth C hb α) (moment_zero hf) p)

omit [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] hu in
theorem wave_operator : wave u f = operator u (fun _ => 1) f :=
  congrArg (fun a => phaseIntegral u a f) (funext fun _ => Complex.ofReal_one.symm)

/-- Lemma `st:strichartz-energy-bridge:derivatives`, item (i): `e_α Sf = i A_{q_α}(λf)`. -/
theorem partialD_wave (hf : Integrable (fun ξ => (1 + ‖ξ‖) ^ 1 • f ξ) volume) (α : Fin 4) :
    partialD C (wave u f) α = fun p =>
      Complex.I * operator u (frameD C u α) (radialPower 1 f) p := by
  funext p
  rw [wave_operator,(partialD_operator C hu (SmoothScalar.constant 1) hf α p).2]
  have hz : frameD C (fun _ : M × Sphere => (1:ℝ)) α = fun _ => 0 := funext fun z =>
    congrArg (fun L => L (C.e α z.1)) (mvfderiv_const (I := I) (c := (1:ℝ)) (x := z.1))
  rw [hz]
  simp only [mul_one]
  have h₀ : operator u (fun _ => 0) f p = 0 := by
    refine Eq.trans (integral_congr_ae (.of_forall fun ξ => ?_)) (integral_zero _ _)
    simp [integrand]
  rw [h₀,add_zero]

/-- Item (ii): `e_i(e_k Sf) = i A_{H_{ik}}(λf) - A_{q_iq_k}(λ²f)`. -/
theorem secondD_wave (hf : Integrable (fun ξ => (1 + ‖ξ‖) ^ 2 • f ξ) volume) (i k : Fin 3)
    (p : M) : secondD C (wave u f) p (i,k) =
      Complex.I * operator u (frameH C u i k) (radialPower 1 f) p -
        operator u (fun z => frameD C u i.succ z * frameD C u k.succ z) (radialPower 2 f) p := by
  have h₁ : Integrable (fun ξ => (1 + ‖ξ‖) ^ 1 • f ξ) volume := lower_moments hf 1 (by norm_num)
  obtain ⟨hd,he⟩ := partialD_operator C hu (frameD_smooth C hu k.succ)
    (radialPower_moment (m := 1) (k := 1) hf) i.succ p
  change partialD C (partialD C (wave u f) k.succ) i.succ p = _
  rw [partialD_wave C hu h₁]
  have hm := ((ContinuousLinearMap.mul ℝ ℂ Complex.I).hasFDerivAt.hasMFDerivAt.comp p
    hd.hasMFDerivAt).mfderiv
  refine (congrArg (fun L => L (C.e i.succ p)) hm).trans ?_
  change Complex.I * partialD C (operator u (frameD C u k.succ) (radialPower 1 f)) i.succ p = _
  rw [he,radialPower_radialPower,mul_add,← mul_assoc,Complex.I_mul_I,neg_one_mul,neg_add_eq_sub]
  rfl

omit C [IsManifold I ∞ M] in
/-- With two moments `Sf` has class `C²` by local extension. -/
theorem wave_extends {m : ℕ} (hf : Integrable (fun ξ => (1 + ‖ξ‖) ^ m • f ξ) volume) :
    LocallyExtends I m (wave u f) :=
  (Restart.Completed.Annular.parametric (smoothScalar_iff.mp hu) (.const 1) hf).1

omit C [IsManifold I ∞ M] in
/-- If every moment is finite then `Sf` is smooth. -/
theorem wave_smooth (hf : ∀ m : ℕ, Integrable (fun ξ => (1 + ‖ξ‖) ^ m • f ξ) volume) :
    LocallyExtends I ∞ (wave u f) :=
  Restart.Completed.Annular.parametric_smooth (smoothScalar_iff.mp hu) (.const 1) hf

/-- The first derivatives of `Φ = S(λ⁻²h)`. -/
theorem partialD_inverse (h : Annular f) (α : Fin 4) (p : M) :
    partialD C (wave u (inversePower 2 f)) α p =
      Complex.I * operator u (frameD C u α) (inversePower 1 f) p := by
  rw [partialD_wave C hu ((inversePower_annular h 2).moment 1)]
  exact congrArg (fun φ => Complex.I * φ p)
    (phaseIntegral_congr (radialPower_inversePower 1 1 f))

/-- The second derivatives of `Φ = S(λ⁻²h)`. -/
theorem secondD_inverse (h : Annular f) (i k : Fin 3) (p : M) :
    secondD C (wave u (inversePower 2 f)) p (i,k) =
      -operator u (fun z => frameD C u i.succ z * frameD C u k.succ z) f p +
        Complex.I * operator u (frameH C u i k) (inversePower 1 f) p := by
  have h₂ : radialPower 2 (inversePower 2 f) =ᵐ[volume] f :=
    (radialPower_inversePower 2 0 f).trans (.of_forall fun ξ => by simp [inversePower])
  rw [secondD_wave C hu ((inversePower_annular h 2).moment 2),neg_add_eq_sub]
  exact congrArg₂ (fun φ ψ => Complex.I * φ p - ψ p)
    (phaseIntegral_congr (radialPower_inversePower 1 1 f)) (phaseIntegral_congr h₂)

end Frame
end Curvature.Strichartz
