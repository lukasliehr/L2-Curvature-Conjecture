import Curvature.AngularCutoff.Calculus
import Curvature.AngularCutoff.Holder
import Curvature.AngularCutoff.Positive
import Curvature.AngularCutoff.Substitution
import Curvature.Measure.ChartDensity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Background for the angular cutoffs

Remark `st:angular:fixed-cutoffs:background`. The theorems state items 1, 2,
4, 6, 13, 14 and 19. The calculus rules of item 1, the matrix bounds of
item 3, the Cauchy--Schwarz bounds of item 15 and the substitution formula of
item 19 are proved in the imported modules of this directory.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Real TensorProduct Topology
noncomputable section

namespace Curvature.AngularCutoff.Background

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : WithTop ℕ∞}

/-- Item 1, the exponential glue function. -/
theorem glue : (∀ s > 0, expNegInvGlue s = Real.exp (-1 / s) ∧ 0 < expNegInvGlue s) ∧
    (∀ s ≤ 0, expNegInvGlue s = 0) ∧ ContDiff ℝ ∞ expNegInvGlue :=
  ⟨fun s hs => ⟨by rw [expNegInvGlue, if_neg hs.not_ge, neg_div, one_div],
    expNegInvGlue.pos_of_pos hs⟩, fun _ => expNegInvGlue.zero_of_nonpos, expNegInvGlue.contDiff⟩

/-- Item 1, quotients on a set and on the whole space. -/
theorem quotient {f g : E → ℝ} :
    (∀ S : Set E, ContDiffOn ℝ n f S → ContDiffOn ℝ n g S → (∀ x ∈ S, g x ≠ 0) →
      ContDiffOn ℝ n (fun x => f x / g x) S) ∧
    (ContDiff ℝ n f → ContDiff ℝ n g → (∀ x, g x ≠ 0) → ContDiff ℝ n fun x => f x / g x) :=
  ⟨fun _ hf hg h => hf.div hg h, fun hf hg h => hf.div hg h⟩

/-- Item 1, the length of a map into a real inner-product space. -/
theorem norm_smooth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : E → H}
    {x : E} (hf : ContDiffAt ℝ n f x) (h : f x ≠ 0) : ContDiffAt ℝ n (fun y => ‖f y‖) x :=
  hf.norm ℝ h

/-- Item 1, real powers on the positive axis and natural powers on the line. -/
theorem powers :
    (∀ a x : ℝ, 0 < x → ContDiffAt ℝ ∞ (fun y => y ^ a) x ∧
      HasDerivAt (fun y => y ^ a) (a * x ^ (a - 1)) x) ∧
    (∀ (p : ℕ) (x : ℝ), HasDerivAt (fun y => y ^ p) (p * x ^ (p - 1)) x) ∧
    ∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ 0) 0 x :=
  ⟨fun a x hx => ⟨Real.contDiffAt_rpow_const_of_ne hx.ne',
    Real.hasDerivAt_rpow_const (.inl hx.ne')⟩, fun p x => hasDerivAt_pow p x,
    fun x => by simpa using hasDerivAt_pow 0 x⟩

/-- Item 2, the local inverse at a point where the differential is a continuous
linear equivalence. -/
theorem local_inverse [CompleteSpace E] {f : E → F} {a : E} (hn : n ≠ 0)
    (hf : ContDiffAt ℝ n f a) {L : E ≃L[ℝ] F} (hd : HasFDerivAt f (L : E →L[ℝ] F) a) :
    ∃ e : OpenPartialHomeomorph E F, ⇑e = f ∧ a ∈ e.source ∧ f a ∈ e.target ∧
      ⇑e.symm = hf.localInverse hd hn ∧ ContDiffAt ℝ n e.symm (f a) :=
  ⟨hf.toOpenPartialHomeomorph f hd hn, rfl, hf.mem_toOpenPartialHomeomorph_source hd hn,
    hf.image_mem_toOpenPartialHomeomorph_target hd hn, rfl, hf.to_localInverse hd hn⟩

/-- Item 2, linear equivalences in finite dimensions are continuous both ways. -/
theorem linear_equivalence [FiniteDimensional ℝ E] (L : E ≃ₗ[ℝ] F) :
    ∃ L' : E ≃L[ℝ] F, (∀ x, L' x = L x) ∧ ∀ y, L'.symm y = L.symm y :=
  ⟨L.toContinuousLinearEquiv, fun _ => rfl, fun _ => rfl⟩

/-- Item 4, Lebesgue measures of closed balls. Negative radii give zero. -/
theorem ball_volumes (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 3)) :
    volume (closedBall x a) = .ofReal a ^ 2 * .ofReal π ∧
    volume (closedBall y a) = .ofReal a ^ 3 * .ofReal (4 * π / 3) ∧
    (0 ≤ a → volume (closedBall x a) < ⊤ ∧ (volume (closedBall x a)).toReal = π * a ^ 2 ∧
      volume (closedBall y a) < ⊤ ∧ (volume (closedBall y a)).toReal = 4 * π * a ^ 3 / 3) := by
  have h₂ := EuclideanSpace.volume_closedBall_fin_two x a
  have h₃ := EuclideanSpace.volume_closedBall_fin_three y a
  rw [mul_comm π 4] at h₃
  refine ⟨h₂, h₃, fun ha => ⟨measure_closedBall_lt_top, ?_, measure_closedBall_lt_top, ?_⟩⟩
  · rw [h₂, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ha,
      ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]
  · rw [h₃, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ha,
      ENNReal.toReal_ofReal (by positivity)]
    ring

section Integrals

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q] {μ : Measure P} {ν : Measure Q}

/-- Item 6 for a real normed target. -/
theorem integral_bound (μ : Measure P) (f : P → G) : ‖∫ x, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ :=
  norm_integral_le_integral_norm f

/-- Item 6 for a complex normed target, through its underlying real space. -/
theorem complex_integral_bound {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (μ : Measure P) (f : P → H) : ‖∫ x, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ :=
  norm_integral_le_integral_norm f

/-- Item 13, attained extrema on a nonempty compact set. -/
theorem compact_extrema {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (hne : K.Nonempty) {f : X → ℝ} (hf : ContinuousOn f K) :
    (∃ x ∈ K, IsMinOn f K x) ∧ ∃ x ∈ K, IsMaxOn f K x :=
  ⟨hK.exists_isMinOn hne hf, hK.exists_isMaxOn hne hf⟩

/-- Item 14, Tonelli in the order `μ`, then `ν`. Only `ν` need be s-finite. -/
theorem tonelli [SFinite ν] {f : P × Q → ℝ≥0∞} (hf : AEMeasurable f (μ.prod ν)) :
    ∫⁻ z, f z ∂μ.prod ν = ∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ :=
  lintegral_prod f hf

/-- Item 14, the Bochner identity for two s-finite measures. -/
theorem fubini [SFinite μ] [SFinite ν] {f : P × Q → G} (hf : Integrable f (μ.prod ν)) :
    ∫ z, f z ∂μ.prod ν = ∫ x, ∫ y, f (x, y) ∂ν ∂μ :=
  integral_prod f hf

/-- Item 14, sigma-finite measures are s-finite. -/
theorem s_finite [SigmaFinite μ] : SFinite μ := inferInstance

/-- Item 14, dominated convergence and Fatou's lemma. -/
theorem limits {f : ℕ → P → G} {g : P → G} {b : P → ℝ} {φ : ℕ → P → ℝ≥0∞} :
    ((∀ n, AEStronglyMeasurable (f n) μ) → Integrable b μ → (∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ b x) →
      (∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
      Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ))) ∧
    ((∀ n, AEMeasurable (φ n) μ) →
      ∫⁻ x, liminf (fun n => φ n x) atTop ∂μ ≤ liminf (fun n => ∫⁻ x, φ n x ∂μ) atTop) :=
  ⟨fun hf hb h hl => tendsto_integral_of_dominated_convergence b hf hb h hl,
    fun h => lintegral_liminf_le' h⟩

end Integrals

/-- Item 14, the tensor norm of a pure tensor and the square sum of the
coefficients in a product orthonormal basis. -/
theorem tensor_norm {𝕜 H K ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [Fintype ι] [Fintype κ]
    (e : OrthonormalBasis ι 𝕜 H) (f : OrthonormalBasis κ 𝕜 K) :
    (∀ (x : H) (y : K), ‖x ⊗ₜ[𝕜] y‖ = ‖x‖ * ‖y‖) ∧
    ∀ a : ι × κ → 𝕜, ‖∑ i, a i • (e i.1 ⊗ₜ[𝕜] f i.2)‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
  classical
  refine ⟨TensorProduct.norm_tmul, fun a => ?_⟩
  let b := e.tensorProduct f
  have hb (i : ι × κ) : b i = e i.1 ⊗ₜ[𝕜] f i.2 := OrthonormalBasis.tensorProduct_apply _ _ i.1 i.2
  simp only [← hb]
  rw [← b.sum_sq_norm_inner_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [b.orthonormal.inner_right_fintype]

/-- Item 19, a countable family of charts covering a second-countable space. -/
theorem countable_subcover {M H ι : Type*} [TopologicalSpace M] [TopologicalSpace H]
    [SecondCountableTopology M] (e : ι → OpenPartialHomeomorph M H)
    (h : ⋃ i, (e i).source = univ) :
    ∃ s : Set ι, s.Countable ∧ ⋃ i ∈ s, (e i).source = univ := by
  obtain ⟨s, hs, he⟩ := TopologicalSpace.isOpen_iUnion_countable (fun i => (e i).source)
    fun i => (e i).open_source
  exact ⟨s, hs, he.trans h⟩

/-- Item 19, the pullback of the density `f(y) dy` by a coordinate change. -/
theorem density_pullback {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Φ : OpenPartialHomeomorph V V}
    (hΦ : ContDiffOn ℝ 1 Φ Φ.source) (f : V → ℝ) {B : Set V} (hs : B ⊆ Φ.source)
    (hB : MeasurableSet B) :
    ∫⁻ y in Φ '' B, ENNReal.ofReal (f y) =
      ∫⁻ x in B, ENNReal.ofReal (f (Φ x) * |(fderiv ℝ Φ x).det|) := by
  rw [(Substitution.integrals (G := ℝ) hΦ hs hB).1]
  exact lintegral_congr fun x => by rw [mul_comm (f _), ENNReal.ofReal_mul (abs_nonneg _)]

end Curvature.AngularCutoff.Background
