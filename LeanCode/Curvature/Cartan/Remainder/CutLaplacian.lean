import Curvature.Geometry.Temporal.Interior.Model
import Curvature.Green.Laplacian.Gradient
import Curvature.Introduction.Development.PhysicalLow.Lapse
import Curvature.Optical.Buffer.Angular.ShearIncrement
import Curvature.ReferenceLapse.Low.Cutoff

/-!
# The Laplacian of a dilated cutoff

For `st:round5-TE:weak-endpoint`. In a global chart the scalar Laplacian is
`g^{ij}(∂_i ∂_j - Γ^k_{ij} ∂_k)`, and the connection coefficients are bounded by the coordinate
derivative of the metric. For `D_x g ∈ L²(dx)` the Laplacian of the cutoff `χ(x/ρ)` tends to zero in
`L²` as `ρ → ∞`. The size of `D_x g` only enters the rate of this limit.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Cartan.Remainder

open Chart (Form christoffel metricTrace oneFormD scalarHessian scalarLaplace traceL)
open Elliptic.ReferenceLapse (Background.b Background.cutoff_b)
open Harmonic (X laplacian volumeMeasure)
open MetricWeights (Comparable)
open ReferenceLapse (ball_measure cutoff cutoff_smooth cutoff_zero)

local notation "I" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 3))
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

/-! ### Forms and their first derivatives -/

section Forms

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A linear map is bounded by the sum of its values on the axes. -/
theorem norm_le_axes (L : X →L[ℝ] F) : ‖L‖ ≤ ∑ k, ‖L (b₃ k)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  have hv : L v = ∑ k, v k • L (b₃ k) := by
    conv_lhs => rw [← (b₃).sum_repr v]
    simp only [map_sum,map_smul,EuclideanSpace.basisFun_repr]
  rw [hv,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v k) (norm_nonneg _)

/-- The entries `∂_k g_{ij}` control the derivative of a smooth form. -/
theorem derivative_entries {G : X → Form X} (hG : ContDiff ℝ ∞ G)
    (h : ∀ i j k, MemLp (fun y => fderiv ℝ (fun z => G z (b₃ i) (b₃ j)) y (b₃ k)) 2 volume) :
    MemLp (fun y => ‖fderiv ℝ G y‖) 2 volume := by
  have he (i j k : Fin 3) (y : X) : fderiv ℝ (fun z => G z (b₃ i) (b₃ j)) y (b₃ k) =
      fderiv ℝ G y (b₃ k) (b₃ i) (b₃ j) := by
    have hd := (hG.differentiable (by simp) y).hasFDerivAt
    have h₁ := ((hd.clm_apply (hasFDerivAt_const (b₃ i) y)).clm_apply
      (hasFDerivAt_const (b₃ j) y)).fderiv
    rw [h₁]
    simp
  have hs : MemLp (fun y => ∑ k, ∑ i, ∑ j,
      ‖fderiv ℝ (fun z => G z (b₃ i) (b₃ j)) y (b₃ k)‖) 2 volume :=
    memLp_finsetSum _ fun k _ => memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ =>
      (h i j k).norm
  refine hs.mono' ((hG.continuous_fderiv (by simp)).norm.aestronglyMeasurable)
    (.of_forall fun y => ?_)
  refine (Real.norm_of_nonneg (norm_nonneg (fderiv ℝ G y))).trans_le ?_
  refine (norm_le_axes _).trans (Finset.sum_le_sum fun k _ => (norm_le_axes _).trans
    (Finset.sum_le_sum fun i _ => (norm_le_axes _).trans (Finset.sum_le_sum fun j _ => ?_)))
  rw [he]

variable {G : X → Form X} {y : X} {Λ : ℝ}

/-- The inverse of a form that is bounded below. -/
theorem inverse_form_le (hΛ : 0 < Λ) (hi : (G y).IsInvertible)
    (hl : ∀ v, Λ⁻¹ * ‖v‖ ^ 2 ≤ G y v v) : ‖(G y).inverse‖ ≤ Λ := by
  refine ContinuousLinearMap.opNorm_le_bound _ hΛ.le fun α => ?_
  have h₁ : G y ((G y).inverse α) = α := hi.self_apply_inverse α
  have h₂ := hl ((G y).inverse α)
  rw [h₁] at h₂
  have h₃ := h₂.trans ((le_abs_self _).trans (α.le_opNorm _))
  rcases (norm_nonneg ((G y).inverse α)).eq_or_lt with h | h
  · rw [← h]
    positivity
  · have h₄ : Λ⁻¹ * ‖(G y).inverse α‖ ≤ ‖α‖ :=
      le_of_mul_le_mul_right ((le_of_eq (by ring)).trans h₃) h
    rwa [inv_mul_le_iff₀ hΛ] at h₄

/-- The coordinate Laplacian is bounded by the second derivative and by the connection
coefficients times the first derivative. -/
theorem scalarLaplace_le (hΛ : 0 < Λ) (hi : (G y).IsInvertible)
    (hl : ∀ v, Λ⁻¹ * ‖v‖ ^ 2 ≤ G y v v) (u : X → ℝ) :
    |scalarLaplace G u y| ≤ ‖traceL (E := X)‖ * (Λ * (‖fderiv ℝ (fderiv ℝ u) y‖ +
      ‖fderiv ℝ u y‖ * (3/2 * Λ * ‖fderiv ℝ G y‖))) := by
  have h₁ : ‖(ContinuousLinearMap.compL ℝ X X ℝ (fderiv ℝ u y)).comp (christoffel G y)‖ ≤
      ‖fderiv ℝ u y‖ * (3/2 * Λ * ‖fderiv ℝ G y‖) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ?_
      (Optical.Buffer.christoffel_norm hΛ hi hl) (norm_nonneg _) (norm_nonneg _))
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact (mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_compL_le ℝ X X ℝ)
      (norm_nonneg _)).trans_eq (one_mul _)
  have h₂ : ‖scalarHessian G u y‖ ≤ ‖fderiv ℝ (fderiv ℝ u) y‖ +
      ‖fderiv ℝ u y‖ * (3/2 * Λ * ‖fderiv ℝ G y‖) :=
    (norm_sub_le _ _).trans (add_le_add_right h₁ _)
  refine ((traceL (E := X)).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (inverse_form_le hΛ hi hl) h₂
    (norm_nonneg _) hΛ.le)

end Forms

/-! ### Dilated functions -/

section Dilated

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ}

theorem dilated_first (f : V → ℝ) (ρ : ℝ) :
    fderiv ℝ (fun z => f (ρ⁻¹ • z)) = fun z => ρ⁻¹ • fderiv ℝ f (ρ⁻¹ • z) :=
  funext fun _ => fderiv_comp_smul ρ⁻¹

theorem dilated_second (hf : ContDiff ℝ ∞ f) (ρ : ℝ) (y : V) :
    fderiv ℝ (fderiv ℝ fun z => f (ρ⁻¹ • z)) y =
      ρ⁻¹ • ρ⁻¹ • fderiv ℝ (fderiv ℝ f) (ρ⁻¹ • y) := by
  have h : ContDiff ℝ ∞ fun z => fderiv ℝ f (ρ⁻¹ • z) :=
    (hf.fderiv_right (m := ∞) (by simp)).comp (contDiff_const_smul ρ⁻¹)
  rw [dilated_first,fderiv_fun_const_smul ((h.differentiable (by simp)) y),
    fderiv_comp_smul (f := fderiv ℝ f) ρ⁻¹]

theorem second_zero (hs : tsupport f ⊆ ball 0 (3/2)) {y : V} (hy : 2 ≤ ‖y‖) :
    fderiv ℝ (fderiv ℝ f) y = 0 := by
  have hn : y ∉ tsupport f := fun hm => by
    have h := mem_ball_zero_iff.mp (hs hm)
    linarith
  have h₁ : fderiv ℝ f =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hn] with z hz
    exact image_eq_zero_of_notMem_tsupport fun hm => hz (tsupport_fderiv_subset ℝ hm)
  rw [h₁.fderiv_eq,fderiv_fun_const]
  rfl

theorem second_bound [FiniteDimensional ℝ V] (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ ball 0 (3/2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y, ‖fderiv ℝ f y‖ ≤ K ∧ ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ K := by
  have h : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  let N (y : V) : ℝ := ‖fderiv ℝ f y‖ + ‖fderiv ℝ (fderiv ℝ f) y‖
  have hN : Continuous N := h.continuous.norm.add (h.continuous_fderiv (by simp)).norm
  have n₁ (y : V) : 0 ≤ ‖fderiv ℝ f y‖ := ContinuousLinearMap.opNorm_nonneg _
  have n₂ (y : V) : 0 ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ := ContinuousLinearMap.opNorm_nonneg _
  have := FiniteDimensional.proper_real V
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:V) 2).exists_bound_of_continuousOn hN.continuousOn
  have h₀ : 0 ≤ K := (norm_nonneg _).trans (hK 0 (mem_closedBall_self zero_le_two))
  have hb (y : V) : N y ≤ K := by
    by_cases hy : ‖y‖ ≤ 2
    · exact (le_abs_self _).trans (hK y (mem_closedBall_zero_iff.mpr hy))
    · have h₂ := second_zero hs (not_le.mp hy).le
      have hn : y ∉ tsupport f := fun hm => by
        have h := mem_ball_zero_iff.mp (hs hm)
        linarith [not_le.mp hy]
      have h₁ : fderiv ℝ f y = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => hn (tsupport_fderiv_subset ℝ hm)
      change ‖fderiv ℝ f y‖ + ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ K
      rw [h₁,h₂,ContinuousLinearMap.opNorm_zero,ContinuousLinearMap.opNorm_zero,add_zero]
      exact h₀
  exact ⟨K,h₀,fun y => ⟨(le_add_of_nonneg_right (n₂ y)).trans (hb y),
    (le_add_of_nonneg_left (n₁ y)).trans (hb y)⟩⟩

/-- The first two derivatives of a dilated function with compact support. -/
theorem dilated_bounds [FiniteDimensional ℝ V] (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ ball 0 (3/2)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ ρ : ℝ, 0 < ρ → ∀ y : V,
      ‖fderiv ℝ (fun z => f (ρ⁻¹ • z)) y‖ ≤ K * ρ⁻¹ ∧
      ‖fderiv ℝ (fderiv ℝ fun z => f (ρ⁻¹ • z)) y‖ ≤ K * ρ⁻¹ ^ 2 ∧
      (2 * ρ ≤ ‖y‖ → ‖fderiv ℝ (fderiv ℝ fun z => f (ρ⁻¹ • z)) y‖ = 0) := by
  obtain ⟨K,hK,h⟩ := second_bound hf hs
  refine ⟨K,hK,fun ρ hρ y => ?_⟩
  have hi := (inv_pos.mpr hρ).le
  have hr : ‖ρ⁻¹‖ = ρ⁻¹ := Real.norm_of_nonneg hi
  refine ⟨?_,?_,fun hy => ?_⟩
  · rw [dilated_first]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [hr,mul_comm]
    exact mul_le_mul_of_nonneg_right (h _).1 hi
  · rw [dilated_second hf]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ((mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_smul_le _ _) (norm_nonneg _)).trans ?_)
    rw [hr,← mul_assoc,← sq,mul_comm]
    exact mul_le_mul_of_nonneg_right (h _).2 (sq_nonneg _)
  · have hy' : 2 ≤ ‖ρ⁻¹ • y‖ := by
      rw [norm_smul,hr,← div_eq_inv_mul,le_div_iff₀ hρ]
      exact hy
    rw [dilated_second hf,second_zero hs hy',smul_zero,smul_zero]
    exact ContinuousLinearMap.opNorm_zero

end Dilated

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
  (c : Diffeomorph I I M X ∞) {g : BilinearField I M} (hg : IsRiemannian I g) {Λ : ℝ}

/-! ### The Laplacian in the global chart -/

/-- The metric in the global chart as a field of forms on `ℝ³`. -/
def coordinateForm (g : BilinearField I M) (c : Diffeomorph I I M X ∞) : X → Form X :=
  fun y => GlobalChart.metric g c y

/-- The scalar Laplacian in the coordinates of the global chart. -/
theorem laplacian_global {n : X → ℝ} (hn : ContDiff ℝ ∞ n) (p : M) :
    laplacian hg (n ∘ c) p = scalarLaplace (coordinateForm g c) n (c p) := by
  have he : inducedField I I c (GlobalChart.metric g c) = g :=
    IsometricPullback.symm c.symm rfl
  rw [IsometricPullback.laplacian_pull c hg (GlobalChart.riemannian c hg) he hn.contMDiff,
    Green.laplace_chart₂ (GlobalChart.riemannian c hg)
      (chart_mem_maximalAtlas («I» := I) (n := ∞) (c p)) (mem_univ _) isOpen_univ
      (hn.contMDiff.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contMDiffOn
      (mem_univ _)]
  exact congrArg (fun G : X → Form X => scalarLaplace G n (c p))
    (Temporal.Interior.coefficients_refl (coordinateForm g c))

/-- The pointwise bound of the Laplacian of the dilated cutoff. -/
theorem cutoff_laplacian_le (hΛ : 1 ≤ Λ) (h : Comparable (GlobalChart.metric g c) Λ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ρ : ℝ, 0 < ρ → ∀ p : M, |laplacian hg (cutoff c ρ) p| ≤
      {q : M | ‖c q‖ < 2 * ρ}.indicator (fun _ => A * ρ⁻¹ ^ 2) p +
        A * ρ⁻¹ * ‖fderiv ℝ (coordinateForm g c) (c p)‖ := by
  obtain ⟨K,hK,hd⟩ := dilated_bounds Background.cutoff_b.1 Background.cutoff_b.2.2.1
  have hp := zero_lt_one.trans_le hΛ
  let T := ‖traceL (E := X)‖
  have hT : 0 ≤ T := norm_nonneg _
  refine ⟨T * Λ * K * (1 + 3/2 * Λ),by positivity,fun ρ hρ p => ?_⟩
  have hr := inv_pos.mpr hρ
  have hb : ContDiff ℝ ∞ fun z : X => Background.b (ρ⁻¹ • z) :=
    Background.cutoff_b.1.comp (contDiff_const_smul ρ⁻¹)
  have hm := (MetricWeights.metric_on (GlobalChart.riemannian c hg)).invertible (c p) (mem_univ _)
  have he : laplacian hg (cutoff c ρ) p =
      scalarLaplace (coordinateForm g c) (fun z => Background.b (ρ⁻¹ • z)) (c p) :=
    laplacian_global c hg hb p
  have hl := scalarLaplace_le (G := coordinateForm g c) hp hm
    (fun v => (h (c p) v).1) (fun z => Background.b (ρ⁻¹ • z))
  set D := ‖fderiv ℝ (coordinateForm g c) (c p)‖
  have hD : 0 ≤ D := norm_nonneg (fderiv ℝ (coordinateForm g c) (c p))
  obtain ⟨d₁,d₂,d₃⟩ := hd ρ hρ (c p)
  have h₂ : ‖fderiv ℝ (fderiv ℝ fun z => Background.b (ρ⁻¹ • z)) (c p)‖ ≤
      {q : M | ‖c q‖ < 2 * ρ}.indicator (fun _ => K * ρ⁻¹ ^ 2) p := by
    by_cases hx : ‖c p‖ < 2 * ρ
    · rwa [indicator_of_mem (show p ∈ {q : M | ‖c q‖ < 2 * ρ} from hx)]
    · rw [indicator_of_notMem (show p ∉ {q : M | ‖c q‖ < 2 * ρ} from hx),d₃ (not_lt.mp hx)]
  have h₃ : {q : M | ‖c q‖ < 2 * ρ}.indicator (fun _ => T * Λ * K * (1 + 3/2 * Λ) * ρ⁻¹ ^ 2) p =
      T * Λ * (1 + 3/2 * Λ) * {q : M | ‖c q‖ < 2 * ρ}.indicator (fun _ => K * ρ⁻¹ ^ 2) p := by
    by_cases hx : p ∈ {q : M | ‖c q‖ < 2 * ρ}
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      ring
    · rw [indicator_of_notMem hx,indicator_of_notMem hx,mul_zero]
  have h₄ : 0 ≤ {q : M | ‖c q‖ < 2 * ρ}.indicator (fun _ => K * ρ⁻¹ ^ 2) p :=
    indicator_nonneg (fun _ _ => by positivity) _
  rw [he,h₃]
  refine hl.trans ?_
  have h₅ := mul_le_mul_of_nonneg_right d₁ (by positivity : 0 ≤ 3/2 * Λ * D)
  have h₆ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h₂ h₅) hp.le) hT
  refine h₆.trans ?_
  have h₇ : 0 ≤ T * Λ * (3/2 * Λ) *
      {q : M | ‖c q‖ < 2 * ρ}.indicator (fun _ => K * ρ⁻¹ ^ 2) p := by positivity
  have h₈ : 0 ≤ T * Λ * K * ρ⁻¹ * D := by positivity
  nlinarith only [h₇,h₈]

/-! ### The limit in `L²` -/

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

local notation "ν" => volumeMeasure hg

/-- A square integrable function of the coordinates is square integrable on the manifold. -/
theorem chart_memLp (hΛ : 1 ≤ Λ) (h : Comparable (GlobalChart.metric g c) Λ) {D : X → ℝ}
    (hc : Continuous D) {p : ℝ≥0∞} (hD : MemLp D p volume) : MemLp (fun x => D (c x)) p ν := by
  refine ⟨(hc.comp c.continuous).aestronglyMeasurable,?_⟩
  have he := GlobalChart.eLpNorm_chart c hg (fun x => D (c x)) p
  simp only [c.apply_symm_apply] at he
  have hm : MetricWeights.measure (GlobalChart.metric g c) ≤
      ENNReal.ofReal (Λ ^ ((3 : ℕ) / 2 : ℝ)) • volume :=
    CoordinateDensity.measure_le (GlobalChart.riemannian c hg).symm hΛ h
  refine (he.symm.trans_le ((eLpNorm_mono_measure _ hm).trans
    (eLpNorm_smul_measure_le _ _ _ _))).trans_lt ?_
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
    hD.2

/-- **The Laplacian of the dilated cutoff tends to zero in `L²`** if the coordinate derivative of
the metric is square integrable. -/
theorem cutoff_laplacian_tendsto (hΛ : 1 ≤ Λ) (h : Comparable (GlobalChart.metric g c) Λ)
    (hD : MemLp (fun y => ‖fderiv ℝ (coordinateForm g c) y‖) 2 volume) :
    Tendsto (fun m : ℕ => eLpNorm (laplacian hg (cutoff c (m+1))) 2 ν) atTop (𝓝 0) := by
  obtain ⟨A,hA,hb⟩ := cutoff_laplacian_le c hg hΛ h
  let D (y : X) := ‖fderiv ℝ (coordinateForm g c) y‖
  have hs : ContDiff ℝ ∞ (coordinateForm g c) :=
    contDiffOn_univ.mp (MetricWeights.metric_on (GlobalChart.riemannian c hg)).smooth
  have cD : Continuous D := (hs.continuous_fderiv (by simp)).norm
  have hD' := chart_memLp c hg hΛ h cD hD
  let V := Λ ^ (3/2:ℝ) * volume.real (ball (0 : X) 1)
  have hV : 0 ≤ V := by
    have := zero_lt_one.trans_le hΛ
    positivity
  have hle (m : ℕ) : eLpNorm (laplacian hg (cutoff c (m+1))) 2 ν ≤
      ENNReal.ofReal (A * √(8 * V) / √(m+1)) +
        ENNReal.ofReal (A * (m+1:ℝ)⁻¹) * eLpNorm (fun x => D (c x)) 2 ν := by
    have hρ : (0:ℝ) < m+1 := by positivity
    let B : Set M := {q | ‖c q‖ < 2 * (m+1:ℝ)}
    have hB : MeasurableSet B := (isOpen_lt c.continuous.norm continuous_const).measurableSet
    refine (eLpNorm_mono_real (g := (B.indicator fun _ => A * (m+1:ℝ)⁻¹ ^ 2) +
      (A * (m+1:ℝ)⁻¹) • fun x => D (c x)) (hb (m+1) hρ)).trans ?_
    refine (eLpNorm_add_le ((measurable_const.indicator hB).aestronglyMeasurable)
      ((cD.comp c.continuous).aestronglyMeasurable.const_smul _) (by norm_num)).trans
      (add_le_add ?_ ?_)
    · rw [eLpNorm_indicator_const hB two_ne_zero ENNReal.ofNat_ne_top,
        Real.enorm_of_nonneg (by positivity)]
      refine (mul_le_mul_right (ENNReal.rpow_le_rpow (ball_measure c hg hΛ h
        (by positivity : (0:ℝ) ≤ 2 * (m+1))) (by positivity)) _).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine congrArg ENNReal.ofReal ?_
      have hq : V * (2 * (m+1:ℝ)) ^ 3 = (m+1:ℝ) ^ 2 * (8 * V * (m+1)) := by ring
      have hz : (√(m+1:ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
      rw [ENNReal.toReal_ofNat,← Real.sqrt_eq_rpow,hq,Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hρ.le,Real.sqrt_mul (by positivity)]
      have hw : (m+1:ℝ)⁻¹ ^ 2 * (m+1) * (√(m+1:ℝ) * √(m+1:ℝ)) = 1 := by
        rw [Real.mul_self_sqrt hρ.le]
        field_simp
      rw [eq_div_iff hz]
      linear_combination (A * √(8 * V)) * hw
    · refine le_of_eq ?_
      rw [eLpNorm_const_smul,Real.enorm_of_nonneg (by positivity)]
      rfl
  have h₁ : Tendsto (fun m : ℕ => ENNReal.ofReal (A * √(8 * V) / √(m+1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop ?_)
    exact Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h₂ : Tendsto (fun m : ℕ => ENNReal.ofReal (A * (m+1:ℝ)⁻¹) *
      eLpNorm (fun x => D (c x)) 2 ν) atTop (𝓝 0) := by
    have ht : Tendsto (fun m : ℕ => ENNReal.ofReal (A * (m+1:ℝ)⁻¹)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      simpa only [mul_zero,one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul A
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const ht (.inr hD'.2.ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hle
  simpa only [add_zero] using h₁.add h₂

end Curvature.Cartan.Remainder
