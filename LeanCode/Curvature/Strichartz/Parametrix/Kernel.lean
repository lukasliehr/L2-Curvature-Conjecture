import Curvature.Strichartz.Parametrix.Radial
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The composition kernel and its dispersive bound

Lemma `st:strichartz-energy-bridge:kernel`. The operators are taken on functions on the slab, and
integrals over a leaf are integrals against a σ-finite measure `ν` on the slab, namely the image of
the leaf volume under the inclusion. `V` is the operator at the frequency `2^j` with a bounded
continuous amplitude, `V†` its formal adjoint, and `K(x,y)` the kernel of `V(t)V(s)†`.
-/

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal NNReal Topology
noncomputable section

namespace Curvature.Strichartz

open Angular (Sphere σ)
open Coarea.Polar (weighted)
open Initial.Differentiate (unit unit_measurable)
open Restart.Completed.Annular (integrand phaseIntegral)
open Sobolev (Domain)

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    {u : M × Sphere → ℝ} {a : M × Sphere → ℂ} {κ : ℝ → ℂ} {ν : Measure M} {A : ℝ}

/-- The factor `e^{iλu(x,ω)}a(x,ω)` of the integrand, zero at the origin. -/
def phaseFactor (u : M × Sphere → ℝ) (a : M × Sphere → ℂ) (z : M × Domain 3) : ℂ :=
  if z.2 = 0 then 0 else
    Complex.exp (Complex.I * (‖z.2‖ * u (z.1,unit z.2) : ℝ)) * a (z.1,unit z.2)

/-- The formal adjoint `V(s)†F` for a function `F` on the slab and a measure `ν` on a leaf. -/
def adjointOperator (ν : Measure M) (u : M × Sphere → ℝ) (a : M × Sphere → ℂ) (κ : ℝ → ℂ) (j : ℤ)
    (F : M → ℂ) (ξ : Domain 3) : ℂ :=
  if ξ = 0 then 0 else conj (κ ((2:ℝ) ^ (-j) * ‖ξ‖)) *
    ∫ y, Complex.exp (-(Complex.I * (‖ξ‖ * u (y,unit ξ) : ℝ))) * conj (a (y,unit ξ)) * F y ∂ν

/-- The kernel of `V(t)V(s)†`. -/
def compositionKernel (u : M × Sphere → ℝ) (a : M × Sphere → ℂ) (κ : ℝ → ℂ) (j : ℤ) (x y : M) : ℂ :=
  ∫ θ, a (x,θ) * conj (a (y,θ)) * radialIntegral κ ((2:ℝ) ^ (-j)) (u (x,θ) - u (y,θ)) ∂σ

omit [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem integrand_factor (h : Domain 3 → ℂ) (x : M) (ξ : Domain 3) :
    integrand u a h x ξ = phaseFactor u a (x,ξ) * h ξ := by
  rw [integrand,phaseFactor]
  split_ifs
  · rw [zero_mul]
  · push_cast
    ring_nf

omit [TopologicalSpace M] [BorelSpace M] in
theorem adjoint_factor (j : ℤ) (F : M → ℂ) (ξ : Domain 3) : adjointOperator ν u a κ j F ξ =
    conj (κ ((2:ℝ) ^ (-j) * ‖ξ‖)) * ∫ y, conj (phaseFactor u a (y,ξ)) * F y ∂ν := by
  rw [adjointOperator]
  split_ifs with hξ
  · simp only [phaseFactor,hξ,if_true,map_zero,zero_mul,integral_zero,mul_zero]
  · congr 1
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [phaseFactor,if_neg hξ,map_mul,← Complex.exp_conj,Complex.conj_I,Complex.conj_ofReal,
      neg_mul]

theorem factor_measurable (hu : Continuous u) (ha : Continuous a) :
    Measurable (phaseFactor u a) := by
  have hz : MeasurableSet {z : M × Domain 3 | z.2 = 0} := measurable_snd (measurableSet_singleton 0)
  have hp : Measurable fun z : M × Domain 3 => (z.1,unit z.2) :=
    measurable_fst.prodMk (unit_measurable.comp measurable_snd)
  refine Measurable.ite hz measurable_const (Measurable.mul ?_ (ha.measurable.comp hp))
  exact Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
    (measurable_snd.norm.mul (hu.measurable.comp hp))))

omit [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem factor_le (hA : ∀ w, ‖a w‖ ≤ A) (z : M × Domain 3) : ‖phaseFactor u a z‖ ≤ A := by
  rw [phaseFactor]
  split_ifs
  · exact norm_zero.trans_le ((norm_nonneg _).trans (hA (z.1,unit z.2)))
  · rw [norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul]
    exact hA _

omit [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem factor_pair_le (hA : ∀ w, ‖a w‖ ≤ A) (z z' : M × Domain 3) :
    ‖phaseFactor u a z * conj (phaseFactor u a z')‖ ≤ A * A := by
  rw [norm_mul,RCLike.norm_conj]
  exact mul_le_mul (factor_le hA z) (factor_le hA z') (norm_nonneg _)
    ((norm_nonneg _).trans (factor_le (u := u) hA z))

namespace RadialCutoff

variable (K : RadialCutoff κ) (j : ℤ)
include K

/-- The dilated cutoff is square integrable in the frequency. -/
theorem dilated_memLp : Continuous (fun ξ : Domain 3 => κ ((2:ℝ) ^ (-j) * ‖ξ‖)) ∧
    MemLp (fun ξ : Domain 3 => κ ((2:ℝ) ^ (-j) * ‖ξ‖)) 2 volume := by
  have hc : Continuous fun ξ : Domain 3 => κ ((2:ℝ) ^ (-j) * ‖ξ‖) :=
    K.smooth.continuous.comp (continuous_const.mul continuous_norm)
  obtain ⟨R,hR⟩ := K.compact.isCompact.isBounded.subset_closedBall 0
  have hj : (0:ℝ) < 2 ^ (-j) := zpow_pos two_pos _
  refine ⟨hc,hc.memLp_of_hasCompactSupport
    (.intro (isCompact_closedBall 0 (R / 2 ^ (-j))) fun ξ hξ => ?_)⟩
  refine image_eq_zero_of_notMem_tsupport fun h => hξ ?_
  have h₁ := mem_closedBall_zero_iff.mp (hR h)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)] at h₁
  exact mem_closedBall_zero_iff.mpr ((le_div_iff₀' hj).mpr h₁)

theorem dilated_sq : Integrable (fun ξ : Domain 3 => ((‖κ ((2:ℝ) ^ (-j) * ‖ξ‖)‖ ^ 2 : ℝ) : ℂ)) :=
  ((K.dilated_memLp j).2.integrable_norm_pow two_ne_zero).ofReal

theorem dilated_integrable {h : Domain 3 → ℂ} (hh : MemLp h 2 volume) :
    Integrable (dilated κ j h) :=
  (dilated_annular K.smooth.continuous K.compact K.positive j hh).integrable

end RadialCutoff

section Adjoint

variable (j : ℤ) {F : M → ℂ}

omit [TopologicalSpace M] [BorelSpace M] in
/-- The formal adjoint vanishes where the cutoff vanishes, and at the origin. -/
theorem adjoint_zero {ξ : Domain 3} (h : κ ((2:ℝ) ^ (-j) * ‖ξ‖) = 0 ∨ ξ = 0) :
    adjointOperator ν u a κ j F ξ = 0 := by
  rcases h with h | h
  · rw [adjoint_factor,h,map_zero,zero_mul]
  · exact if_pos h

omit [TopologicalSpace M] [BorelSpace M] in
theorem adjoint_le (hA : ∀ w, ‖a w‖ ≤ A) (hF : Integrable F ν) (ξ : Domain 3) :
    ‖adjointOperator ν u a κ j F ξ‖ ≤ (A * ∫ y, ‖F y‖ ∂ν) * ‖κ ((2:ℝ) ^ (-j) * ‖ξ‖)‖ := by
  rw [adjoint_factor,norm_mul,RCLike.norm_conj,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hF.norm.const_mul A) (.of_forall fun y => ?_)
  rw [norm_mul,RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_right (factor_le hA _) (norm_nonneg _)

variable [SFinite ν] (hu : Continuous u) (ha : Continuous a) (hF : Integrable F ν)
include hu ha hF

/-- The formal adjoint of an integrable function is a Borel function of the frequency. -/
theorem adjoint_measurable (hκ : Measurable κ) : Measurable (adjointOperator ν u a κ j F) := by
  have he : adjointOperator ν u a κ j F = fun ξ => conj (κ ((2:ℝ) ^ (-j) * ‖ξ‖)) *
      ∫ y, conj (phaseFactor u a (y,ξ)) * hF.1.mk F y ∂ν := by
    funext ξ
    rw [adjoint_factor]
    exact congrArg _ (integral_congr_ae (hF.1.ae_eq_mk.mono fun y hy =>
      congrArg (conj (phaseFactor u a (y,ξ)) * ·) hy))
  rw [he]
  have h₁ : Measurable fun z : Domain 3 × M => conj (phaseFactor u a (z.2,z.1)) * hF.1.mk F z.2 :=
    (Complex.continuous_conj.measurable.comp ((factor_measurable hu ha).comp measurable_swap)).mul
      (hF.1.stronglyMeasurable_mk.measurable.comp measurable_snd)
  exact (Complex.continuous_conj.measurable.comp
    (hκ.comp (measurable_const.mul measurable_norm))).mul
      h₁.stronglyMeasurable.integral_prod_right.measurable

variable (hA : ∀ w, ‖a w‖ ≤ A) (K : RadialCutoff κ)
include hA K

theorem adjoint_memLp : MemLp (adjointOperator ν u a κ j F) 2 volume :=
  (K.dilated_memLp j).2.of_le_mul
    (adjoint_measurable j hu ha hF K.smooth.continuous.measurable).aestronglyMeasurable
    (.of_forall (adjoint_le j hA hF))

/-- Item (a): the pairing of `V(s)h` with `F` converges absolutely and is the pairing of `h` with
`V(s)†F`. -/
theorem adjoint_pairing {h : Domain 3 → ℂ} (hh : MemLp h 2 volume) :
    Integrable (fun y => frequencyOperator u a κ j h y * conj (F y)) ν ∧
      Integrable (fun ξ => h ξ * conj (adjointOperator ν u a κ j F ξ)) ∧
      ∫ y, frequencyOperator u a κ j h y * conj (F y) ∂ν =
        ∫ ξ, h ξ * conj (adjointOperator ν u a κ j F ξ) := by
  let f (y : M) (ξ : Domain 3) : ℂ := phaseFactor u a (y,ξ) * (conj (F y) * dilated κ j h ξ)
  have hc : Integrable (fun y => conj (F y)) ν :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hF
  have hf : Integrable (Function.uncurry f) (ν.prod volume) :=
    (hc.mul_prod (K.dilated_integrable j hh)).bdd_mul
      (factor_measurable hu ha).aestronglyMeasurable (.of_forall (factor_le hA))
  have h₁ (y : M) : ∫ ξ, f y ξ = frequencyOperator u a κ j h y * conj (F y) := by
    rw [frequencyOperator,phaseIntegral,← integral_mul_const]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only [f,integrand_factor]
    ring
  have h₂ (ξ : Domain 3) : ∫ y, f y ξ ∂ν = h ξ * conj (adjointOperator ν u a κ j F ξ) := by
    rw [adjoint_factor,map_mul,Complex.conj_conj,← integral_conj,← mul_assoc,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [f,dilated,map_mul,Complex.conj_conj]
    ring
  have h₃ := integral_integral_swap hf
  have h₄ := hf.integral_prod_left
  have h₅ := hf.integral_prod_right
  simp only [Function.uncurry,h₁,h₂] at h₃ h₄ h₅
  exact ⟨h₄,h₅,h₃⟩

/-- If `V(s)` is bounded on `L²` then its adjoint is given by `V(s)†` on `L¹ ∩ L²`. -/
theorem adjoint_eq (T : Lp ℂ 2 (volume : Measure (Domain 3)) →L[ℂ] Lp ℂ 2 ν)
    (hT : ∀ h, T h =ᵐ[ν] frequencyOperator u a κ j h) (hF₂ : MemLp F 2 ν) :
    ContinuousLinearMap.adjoint T (hF₂.toLp F) =
      (adjoint_memLp j hu ha hF hA K).toLp (adjointOperator ν u a κ j F) := by
  refine ext_inner_left ℂ fun h => ?_
  rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
  have h₁ : ∫ y, inner ℂ (T h y) (hF₂.toLp F y) ∂ν =
      conj (∫ y, frequencyOperator u a κ j h y * conj (F y) ∂ν) := by
    rw [← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [hT h,hF₂.coeFn_toLp] with y h₁ h₂
    rw [h₁,h₂,RCLike.inner_apply,map_mul,Complex.conj_conj,mul_comm]
  have h₂ : ∫ ξ, inner ℂ (h ξ) ((adjoint_memLp j hu ha hF hA K).toLp _ ξ) =
      conj (∫ ξ, h ξ * conj (adjointOperator ν u a κ j F ξ)) := by
    rw [← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [(adjoint_memLp j hu ha hF hA K).coeFn_toLp] with ξ h₂
    rw [h₂,RCLike.inner_apply,map_mul,Complex.conj_conj,mul_comm]
  rw [h₁,h₂,(adjoint_pairing j hu ha hF hA K (Lp.memLp h)).2.2]

end Adjoint

section Composition

variable (hu : Continuous u) (ha : Continuous a) (hA : ∀ w, ‖a w‖ ≤ A) (K : RadialCutoff κ) (j : ℤ)
include hu ha hA K

/-- The spectral form of the kernel is absolutely integrable. -/
theorem kernel_integrable (x y : M) : Integrable (fun ξ : Domain 3 =>
    phaseFactor u a (x,ξ) * conj (phaseFactor u a (y,ξ)) *
      ((‖κ ((2:ℝ) ^ (-j) * ‖ξ‖)‖ ^ 2 : ℝ) : ℂ)) := by
  have hp (z : M) : Measurable fun ξ : Domain 3 => phaseFactor u a (z,ξ) :=
    (factor_measurable hu ha).comp (measurable_const.prodMk measurable_id)
  refine (K.dilated_sq j).bdd_mul (c := A * A)
    ((hp x).mul (Complex.continuous_conj.measurable.comp (hp y))).aestronglyMeasurable
    (.of_forall fun ξ => factor_pair_le hA _ _)

/-- The kernel in polar coordinates. -/
theorem kernel_polar (x y : M) : compositionKernel u a κ j x y =
    ∫ ξ : Domain 3, phaseFactor u a (x,ξ) * conj (phaseFactor u a (y,ξ)) *
      ((‖κ ((2:ℝ) ^ (-j) * ‖ξ‖)‖ ^ 2 : ℝ) : ℂ) := by
  have hp (z : M) : Measurable fun ξ : Domain 3 => phaseFactor u a (z,ξ) :=
    (factor_measurable hu ha).comp (measurable_const.prodMk measurable_id)
  have hm : Measurable fun ξ : Domain 3 => phaseFactor u a (x,ξ) * conj (phaseFactor u a (y,ξ)) *
      ((‖κ ((2:ℝ) ^ (-j) * ‖ξ‖)‖ ^ 2 : ℝ) : ℂ) :=
    ((hp x).mul (Complex.continuous_conj.measurable.comp (hp y))).mul
      (Complex.continuous_ofReal.comp ((K.dilated_memLp j).1.norm.pow 2)).measurable
  rw [(Coarea.Polar.polar_complex hm (kernel_integrable hu ha hA K j x y)).2.1]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  simp only [radialIntegral]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr₀ : (0:ℝ) < r := hr
  have hn : ‖r • (θ.val : Domain 3)‖ = r := by
    rw [norm_smul,Real.norm_of_nonneg hr₀.le,show ‖(θ.val : Domain 3)‖ = 1 from
      mem_sphere_zero_iff_norm.mp θ.property,mul_one]
  have hz : r • (θ.val : Domain 3) ≠ 0 := norm_pos_iff.mp (hn.symm ▸ hr₀)
  have he : Complex.exp (Complex.I * (r * (u (x,θ) - u (y,θ)) : ℝ)) =
      Complex.exp (Complex.I * (r * u (x,θ) : ℝ)) *
        conj (Complex.exp (Complex.I * (r * u (y,θ) : ℝ))) := by
    rw [← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [weighted,phaseFactor,if_neg hz,hn,Initial.RowRadial.unit_ray θ hr₀,he,map_mul,
    Complex.real_smul]
  push_cast
  ring

/-- Item (b): the composition is an integral operator with the kernel `K`. -/
theorem composition [SFinite ν] {F : M → ℂ} (hF : Integrable F ν) (x : M) :
    Integrable (fun y => compositionKernel u a κ j x y * F y) ν ∧
      frequencyOperator u a κ j (adjointOperator ν u a κ j F) x =
        ∫ y, compositionKernel u a κ j x y * F y ∂ν := by
  let q (ξ : Domain 3) : ℂ := ((‖κ ((2:ℝ) ^ (-j) * ‖ξ‖)‖ ^ 2 : ℝ) : ℂ)
  let f (y : M) (ξ : Domain 3) : ℂ :=
    phaseFactor u a (x,ξ) * conj (phaseFactor u a (y,ξ)) * (F y * q ξ)
  have hf : Integrable (Function.uncurry f) (ν.prod volume) := by
    refine (hF.mul_prod (K.dilated_sq j)).bdd_mul (c := A * A) (Measurable.mul
      ((factor_measurable hu ha).comp (measurable_const.prodMk measurable_snd))
      (Complex.continuous_conj.measurable.comp (factor_measurable hu ha))).aestronglyMeasurable
      (.of_forall fun z => factor_pair_le hA _ _)
  have h₁ (y : M) : ∫ ξ, f y ξ = compositionKernel u a κ j x y * F y := by
    rw [kernel_polar hu ha hA K,← integral_mul_const]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only [f,q]
    ring
  have h₂ (ξ : Domain 3) : ∫ y, f y ξ ∂ν =
      integrand u a (dilated κ j (adjointOperator ν u a κ j F)) x ξ := by
    have hq : q ξ = κ ((2:ℝ) ^ (-j) * ‖ξ‖) * conj (κ ((2:ℝ) ^ (-j) * ‖ξ‖)) := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [integrand_factor,dilated,adjoint_factor,← mul_assoc,← mul_assoc,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [f,hq]
    ring
  have h₃ := integral_integral_swap hf
  have h₄ := hf.integral_prod_left
  simp only [Function.uncurry,h₁,h₂] at h₃ h₄
  exact ⟨h₄,h₃.symm⟩

omit ha [MeasurableSpace M] [BorelSpace M] in
/-- Item (c): the dispersive bound of the kernel at two different times. -/
theorem kernel_le {t : M → ℝ} {CD : ℝ≥0} (hD : Inputs.Disp t u CD) (j : ℕ) {x y : M}
    (hne : t x ≠ t y) : ‖compositionKernel u a κ j x y‖ ≤
      2 * radialSize κ * CD * A ^ 2 * 2 ^ (2 * j) / |t x - t y| := by
  have hΛ : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA (x,⟨EuclideanSpace.single 0 1,by simp⟩))
  have hs := RadialCutoff.size_nonneg (κ := κ)
  have hd := hD x y hne (2 ^ j) hΛ
  have hc (z : M) : Continuous fun θ : Sphere => u (z,θ) :=
    hu.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun θ : Sphere =>
      1 / (1 + ((2:ℝ) ^ j) ^ 2 * (u (y,θ) - u (x,θ)) ^ 2)) σ := by
    refine Continuous.integrable_of_hasCompactSupport (continuous_const.div (continuous_const.add
      (continuous_const.mul (((hc y).sub (hc x)).pow 2))) fun θ => ?_) (.of_compactSpace _)
    positivity
  have h₁ : ‖compositionKernel u a κ j x y‖ ≤ ∫ θ, A ^ 2 * (2 * radialSize κ * ((2:ℝ) ^ j) ^ 3) *
      (1 / (1 + ((2:ℝ) ^ j) ^ 2 * (u (y,θ) - u (x,θ)) ^ 2)) ∂σ := by
    refine norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall fun θ => ?_)
    have h₂ := K.radialIntegral_le (Λ := 2 ^ j) (by positivity) (u (x,θ) - u (y,θ))
    rw [zpow_neg,zpow_natCast,norm_mul,norm_mul,RCLike.norm_conj,sub_sq_comm (u (y,θ))]
    refine (mul_le_mul (mul_le_mul (hA _) (hA _) (norm_nonneg _) hA₀) h₂ (norm_nonneg _)
      (mul_nonneg hA₀ hA₀)).trans_eq ?_
    ring
  rw [integral_const_mul] at h₁
  refine (h₁.trans (mul_le_mul_of_nonneg_left hd (by positivity))).trans_eq ?_
  have hz : |t x - t y| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
  rw [mul_comm 2 j,pow_mul]
  field_simp

/-- The dispersive bound `L¹(Σ_s) → L^∞(Σ_t)` of the composition. -/
theorem dispersive_bound [SFinite ν] {t : M → ℝ} {CD : ℝ≥0} (hD : Inputs.Disp t u CD) (j : ℕ)
    {s : ℝ} (hν : ∀ᵐ y ∂ν, t y = s) {F : M → ℂ} (hF : Integrable F ν) {x : M} (hx : t x ≠ s) :
    ‖frequencyOperator u a κ j (adjointOperator ν u a κ j F) x‖ ≤
      2 * radialSize κ * CD * A ^ 2 * 2 ^ (2 * j) / |t x - s| * ∫ y, ‖F y‖ ∂ν := by
  rw [(composition hu ha hA K j hF x).2,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hF.norm.const_mul _) ?_
  filter_upwards [hν] with y hy
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [← hy]
  exact kernel_le hu hA K hD j (hy ▸ hx)

end Composition

section Leaf

open Manifold

variable [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]
    [SecondCountableTopology M] {g : BilinearField (𝓡∂ 4) M} {J : Time.Domain} {t : M → ℝ}
    {b c : ℝ} {o : DivCurl.TimeOrientation (𝓡∂ 4) g}
    [∀ s : J, ChartedSpace Harmonic.X (Temporal.Leaf J t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,Harmonic.X) ∞ (Temporal.Leaf J t s)]
    (h : Atoms.FramedSlab g J t b c o)

attribute [local instance] Atoms.FramedSlab.countable

/-- The image of the volume of a leaf in the slab. Functions on the leaf are restrictions of
functions on the slab, and their integrals are integrals against this measure. -/
def leafImage (s : J) : Measure M := (h.slab.volume s).map (Temporal.inclusion J t s)

theorem leafImage_properties (s : J) : SigmaFinite (leafImage h s) ∧
    (∀ᵐ y ∂leafImage h s, t y = s) ∧ leafImage h s = h.slab.slab.slice
      (EuclideanSpace.basisFun (Fin 3) ℝ) s := by
  have he : Topology.IsEmbedding (Temporal.inclusion J t s) := .subtypeVal
  have hc : IsClosed (range (Temporal.inclusion J t s)) := by
    rw [show range (Temporal.inclusion J t s) = {p | t p = s} from Subtype.range_val]
    exact isClosed_eq h.slab.clock_smooth.continuous continuous_const
  have hm : MeasurableEmbedding (Temporal.inclusion J t s) :=
    he.measurableEmbedding hc.measurableSet
  haveI : SigmaFinite (h.slab.volume s) :=
    ((h.slab.slab.sliceVolume_properties (EuclideanSpace.basisFun (Fin 3) ℝ) s).2.2)
  refine ⟨hm.sigmaFinite_map,?_,(h.slab.slab.slice_eq _ s).symm⟩
  rw [leafImage,hm.ae_map_iff]
  exact .of_forall fun y => y.property

end Leaf
end Curvature.Strichartz
