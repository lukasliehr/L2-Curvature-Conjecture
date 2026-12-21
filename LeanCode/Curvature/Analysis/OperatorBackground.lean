import Curvature.Calculus.Volume
import Curvature.Heat.Background.Rules
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Operator estimates and completion

Part 2, `st:operator-a:background`. Some items are shared with other
parts of the argument.

* B1 uses `Parabolic.lp_complete` and `Parabolic.lp_norm`.
* B3 and B20 use `holder_nonneg_integral`, `holder_smul_classes`
  and `holder_lengths_classes`.
* B14 also uses `Heat.Background.dominated`, `DominatedNorm.one`,
  `DominatedNorm.tails`, `DominatedNorm.euclidean` and `DominatedNorm.completed`.
* B24 uses `Heat.Background.chain` and `Heat.Background.bilinear`
  with the extension rule below.
* B27 uses `absolute_sums`.
* B30 uses `Volume.box_volume`, `Volume.bounded` and `Volume.open_pos`.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Curvature.OperatorBackground

variable {𝕜 H E F : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- B2. Only the projected subspace needs to be complete. -/
theorem projection (K : Submodule 𝕜 H) [CompleteSpace K] :
    IsCompl K Kᗮ ∧ ‖K.orthogonalProjectionOnto‖ ≤ 1 ∧
    ∀ x : H, x - (K.orthogonalProjectionOnto x : H) ∈ Kᗮ ∧
      ‖K.orthogonalProjectionOnto x‖ ≤ ‖x‖ ∧
      ∀ y : K, x - (y : H) ∈ Kᗮ → K.orthogonalProjectionOnto x = y :=
  ⟨K.isCompl_orthogonal, K.orthogonalProjectionOnto_norm_le,
    fun x => ⟨K.sub_starProjection_mem_orthogonal x, K.norm_orthogonalProjectionOnto_apply_le x,
      fun y h => Subtype.ext (K.eq_starProjection_of_mem_orthogonal y.property h)⟩⟩

theorem closed_complete [CompleteSpace H] (K : Submodule 𝕜 H) (hK : IsClosed (K : Set H)) :
    CompleteSpace K := hK.completeSpace_coe

/-- B9, allowing a zero lower-bound constant and an incomplete target. -/
theorem closed_range [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [CompleteSpace E]
    (A : E →L[𝕜] F) {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, ‖x‖ ≤ c * ‖A x‖) :
    IsClosed (range A) :=
  (AddMonoidHomClass.antilipschitz_of_bound A (K := ⟨c,hc⟩) h).isClosed_range A.uniformContinuous

/-- B14. Each successive inequality may have its own exceptional set. -/
theorem monotone_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ≥0∞} (hm : ∀ n, Measurable (f n))
    (hi : ∀ n, f n ≤ᵐ[μ] f (n + 1)) {g : X → ℝ≥0∞}
    (hg : g =ᵐ[μ] fun x => ⨆ n, f n x) :
    (∫⁻ x, g x ∂μ) = ⨆ n, ∫⁻ x, f n x ∂μ :=
  (lintegral_congr_ae hg).trans (lintegral_iSup_ae hm hi)

/-- B15 also holds without finite dimensionality. -/
theorem measurable {X : Type*} [MeasurableSpace X] [MeasurableSpace E] [BorelSpace E]
    {f : X → E} (hf : StronglyMeasurable f) : Measurable f := hf.measurable

/-- B16. -/
theorem finite_dimensional (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] :
    CompleteSpace E ∧ ProperSpace E ∧
    ∀ s : Set E, IsCompact s ↔ IsClosed s ∧ Bornology.IsBounded s := by
  letI := FiniteDimensional.proper_rclike 𝕜 E
  exact ⟨FiniteDimensional.complete 𝕜 E, inferInstance, fun _ => Metric.isCompact_iff_isClosed_bounded⟩

theorem finite_subspace [NormedSpace 𝕜 E] (S : Submodule 𝕜 E) [FiniteDimensional 𝕜 S] :
    IsClosed (S : Set E) := S.closed_of_finiteDimensional

/-- B19. The inner product in the text has first slot linear. -/
theorem norm_identities (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E] (x y : E) :
    ‖⟪y,x⟫_𝕜‖ ≤ ‖x‖ * ‖y‖ ∧
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * RCLike.re ⟪y,x⟫_𝕜 + ‖y‖ ^ 2 ∧
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * RCLike.re ⟪y,x⟫_𝕜 + ‖y‖ ^ 2 ∧
    (⟪y,x⟫_𝕜 = 0 → ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 ∧
      ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have ha := norm_add_sq (𝕜 := 𝕜) x y
  have hs := norm_sub_sq (𝕜 := 𝕜) x y
  rw [inner_re_symm] at ha hs
  refine ⟨(norm_inner_le_norm y x).trans_eq (mul_comm _ _),ha,hs,fun h => ?_⟩
  simp [ha,hs,h]

/-- B21, including the zero interval and either orientation. -/
theorem fundamental [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {t x : ℝ}
    (hd : ∀ s ∈ uIcc t x, DifferentiableAt ℝ f s)
    (hi : IntegrableOn (deriv f) (Ioc (min t x) (max t x))) :
    f x - f t = (∫ s in t..x, deriv f s) ∧ (t = x → (∫ s in t..x, deriv f s) = 0) :=
  ⟨(intervalIntegral.integral_deriv_eq_sub hd (intervalIntegrable_iff.mpr hi)).symm,
    fun h => by simp [h]⟩

theorem interval_integrable [NormedSpace ℝ E] {f : ℝ → E} {U : Set ℝ} {a b : ℝ}
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (h : uIcc a b ⊆ U) :
    IntervalIntegrable (deriv f) volume a b :=
  ((hf.continuousOn_deriv_of_isOpen ho le_rfl).mono h).intervalIntegrable

/-- B22. -/
theorem unique_limit {X Y : Type*} [TopologicalSpace Y] [T2Space Y] {l : Filter X} [l.NeBot]
    {f : X → Y} {a b : Y} (ha : Tendsto f l (𝓝 a)) (hb : Tendsto f l (𝓝 b)) : a = b :=
  tendsto_nhds_unique ha hb

section Linear

variable {k : Type*} [NontriviallyNormedField k] [NormedSpace k E] [NormedSpace k F]

/-- B24. Any extension agreeing in an open neighbourhood has the same derivative. -/
theorem derivative_congr {f g : E → F} {A : E →L[k] F} {x : E} {U : Set E}
    (ho : IsOpen U) (hx : x ∈ U) (he : EqOn f g U) (hf : HasFDerivAt f A x) :
    HasFDerivAt g A x :=
  hf.congr_of_eventuallyEq (Filter.mem_of_superset (ho.mem_nhds hx) fun _ hy => (he hy).symm)

/-- B25. Neither injectivity nor continuity of the dense linear map is needed. -/
theorem dense_extension {D : Type*} [AddCommGroup D] [Module k D] [CompleteSpace F]
    (e : D →ₗ[k] E) (f : D →ₗ[k] F) (hd : DenseRange e) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ‖f x‖ ≤ c * ‖e x‖) :
    (∀ x, f.extendOfNorm e (e x) = f x) ∧
    (∀ T : E →L[k] F, (∀ x, T (e x) = f x) → T = f.extendOfNorm e) ∧
    (∀ z, ‖f.extendOfNorm e z‖ ≤ c * ‖z‖) ∧ ‖f.extendOfNorm e‖ ≤ c :=
  ⟨LinearMap.extendOfNorm_eq hd ⟨c,h⟩,
    fun T hT => (LinearMap.extendOfNorm_unique hd c h T (LinearMap.ext hT)).symm,
    LinearMap.norm_extendOfNorm_apply_le hd c h, LinearMap.opNorm_extendOfNorm_le hd hc h⟩

end Linear

/-- B26 follows by making all faces of the B30 box coincide. -/
theorem singleton {ι : Type*} [Fintype ι] [Nonempty ι] (x : EuclideanSpace ℝ ι) :
    volume ({x} : Set (EuclideanSpace ℝ ι)) = 0 ∧
      (volume : Measure (EuclideanSpace ℝ ι)).completion {x} = 0 := by
  have he : Volume.box x x = {x} := by
    ext y
    simp only [Volume.box, mem_setOf_eq, mem_singleton_iff]
    exact ⟨fun h => PiLp.ext fun i => le_antisymm (h i).2 (h i).1, by rintro rfl; simp⟩
  have h := (Volume.box_volume (a := x) (b := x) fun _ => le_rfl).1
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [he, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), ENNReal.ofReal_zero] at h
  exact ⟨h,h⟩

end Curvature.OperatorBackground
