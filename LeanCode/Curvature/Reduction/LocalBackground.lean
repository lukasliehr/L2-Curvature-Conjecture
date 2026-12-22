import Curvature.Calculus.CartesianBall
import Curvature.Calculus.DeterminantComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Local background for the geometric sizes

Remark `st:reduction:local-background`. The time estimates and the
pairings use the library's real and complex scalar conventions.
All nonnegative integrals and powers below are extended-valued.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal InnerProductSpace Topology Real
noncomputable section

namespace Curvature.Reduction.LocalBackground

variable {A : Type*} [MeasurableSpace A] {μ : Measure A}

theorem conversions (t : ℝ) (b : ℝ≥0∞) :
    (0:ℝ≥0∞) * ⊤ = 0 ∧ (ENNReal.ofReal t).toReal = max t 0 ∧
    (b < ⊤ → ENNReal.ofReal b.toReal = b) :=
  ⟨zero_mul _,ENNReal.toReal_ofReal',fun hb => ENNReal.ofReal_toReal hb.ne⟩

/- 1. Limits of integrals. -/

theorem nonnegative (μ : Measure A) {f : ℕ → A → ℝ≥0∞} (hf : ∀ j, Measurable (f j)) :
    (∫⁻ x, liminf (fun j => f j x) atTop ∂μ) ≤ liminf (fun j => ∫⁻ x, f j x ∂μ) atTop ∧
    (Monotone f → (∫⁻ x, ⨆ j, f j x ∂μ) = ⨆ j, ∫⁻ x, f j x ∂μ) :=
  ⟨lintegral_liminf_le hf,lintegral_iSup hf⟩

theorem dominated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → A → E} {v : A → E} {b : A → ℝ}
    (hu : ∀ j, AEStronglyMeasurable (u j) μ) (hb : Integrable b μ)
    (h : ∀ j, ∀ᵐ x ∂μ, ‖u j x‖ ≤ b x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun j => u j x) atTop (𝓝 (v x))) :
    Tendsto (fun j => ∫ x, u j x ∂μ) atTop (𝓝 (∫ x, v x ∂μ)) :=
  tendsto_integral_of_dominated_convergence b hu hb h ht

/- 2. Euclidean sums, L² pairings and extended norms. -/

theorem inner_bound {𝕜 V : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] (u v : V) :
    ‖⟪u,v⟫_𝕜‖ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v

theorem coordinates {𝕜 I : Type*} [RCLike 𝕜] [Fintype I] (u v : I → 𝕜) :
    ⟪(WithLp.toLp 2 u : EuclideanSpace 𝕜 I),WithLp.toLp 2 v⟫_𝕜 = ∑ i, v i * star (u i) :=
  EuclideanSpace.inner_toLp_toLp u v

theorem squares {I : Type*} [Fintype I] (u : I → ℝ) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ I)‖ ^ 2 = ∑ i, (u i)^2 :=
  EuclideanSpace.real_norm_sq_eq _

theorem finite_cauchy {I : Type*} (S : Finset I) (f g : I → ℝ) :
    (∑ i ∈ S, f i * g i)^2 ≤ (∑ i ∈ S, f i ^ 2) * ∑ i ∈ S, g i ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq S f g

theorem pairing {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (F G : Lp E 2 μ) :
    Integrable (fun x => ⟪F x,G x⟫_𝕜) μ ∧ (∫ x, ⟪F x,G x⟫_𝕜 ∂μ) = ⟪F,G⟫_𝕜 :=
  ⟨L2.integrable_inner F G,(L2.inner_def F G).symm⟩

theorem real_pairing (F G : Lp ℝ 2 μ) :
    Integrable (fun x => F x * G x) μ ∧ (∫ x, F x * G x ∂μ) = ⟪F,G⟫_ℝ := by
  simpa only [Real.inner_apply] using pairing (𝕜 := ℝ) F G

theorem integral_cauchy {f g : A → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, f x * g x ∂μ) ≤
      (∫⁻ x, f x ^ (2:ℝ) ∂μ) ^ (1/2:ℝ) * (∫⁻ x, g x ^ (2:ℝ) ∂μ) ^ (1/2:ℝ) :=
  ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg

theorem triangle {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E] [ContinuousAdd E]
    {f g : A → E} {p : ℝ≥0∞} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hp : 1 ≤ p) : eLpNorm (f + g) p μ ≤ eLpNorm f p μ + eLpNorm g p μ :=
  eLpNorm_add_le hf hg hp

theorem two (μ : Measure A) (f : A → ℝ) :
    eLpNorm f 2 μ = (∫⁻ x, ENNReal.ofReal |f x| ^ (2:ℝ) ∂μ) ^ (1/2:ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  simp only [← ofReal_norm,Real.norm_eq_abs,ENNReal.toReal_ofNat]

theorem counting [MeasurableSingletonClass A] (f : A → ℝ) :
    eLpNorm f 2 Measure.count = (∑' x, ENNReal.ofReal |f x| ^ (2:ℝ)) ^ (1/2:ℝ) := by
  rw [two,lintegral_count]

/- 3. Matrix bounds and the two volume conventions. -/

theorem determinant {G : Matrix (Fin 3) (Fin 3) ℝ} {Q : ℝ} (hs : G.IsSymm) (hq : 1 ≤ Q)
    (h : ∀ v : Fin 3 → ℝ, Q⁻¹ * (∑ i, v i ^ 2) ≤ v ⬝ᵥ G *ᵥ v ∧
      v ⬝ᵥ G *ᵥ v ≤ Q * ∑ i, v i ^ 2) :
    let e := (isHermitian_iff_isSymm.mpr hs).eigenvalues
    (∀ i, e i ∈ Icc Q⁻¹ Q) ∧ G.det = (∏ i, e i) ∧
      Q ^ (-(3:ℝ)/2) ≤ √G.det ∧ √G.det ≤ Q ^ (3/2:ℝ) :=
  DeterminantComparison.cartesian hs hq h

theorem volume_ball (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    volume (Metric.ball x r) = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (π * 4 / 3) :=
  EuclideanSpace.volume_ball_fin_three x r

theorem cartesian (x : Fin 3 → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    let m := Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))
    (m (CartesianBall.ball x r)).toReal = 4 * π / 3 * r^3 :=
  (CartesianBall.volume_eq x hr).2.2.2

/- 4 and 5. Numerical and interval bounds. -/

theorem trigonometry :
    (78:ℝ)/25 < 3.14 ∧ 3.14 < π ∧ π < 4 ∧
    ∀ x : ℝ, 1 - x^2/2 ≤ Real.cos x ∧ Real.cos x ≤ 1 :=
  ⟨by norm_num,Real.pi_gt_d2,Real.pi_lt_four,
    fun x => ⟨Real.one_sub_sq_div_two_le_cos,Real.cos_le_one x⟩⟩

theorem increment {a L s : ℝ} {f : ℝ → ℝ} (ha : 0 ≤ a)
    (hc : ContinuousOn f (Icc 0 a)) (hd : DifferentiableOn ℝ f (Ioo 0 a))
    (hb : ∀ t ∈ Ioo 0 a, deriv f t ≤ L) (hs : s ∈ Icc 0 a) :
    f s - f 0 ≤ L * (s-0) :=
  (convex_Icc 0 a).image_sub_le_mul_sub_of_deriv_le hc (by rwa [interior_Icc])
    (by rwa [interior_Icc]) 0 (left_mem_Icc.mpr ha) s hs hs.1

/- 6. Monotonicity and multiplication, including zero and infinity. -/

theorem integral_rules (μ : Measure A) (f g : A → ℝ≥0∞) (c : ℝ≥0∞) :
    (f ≤ g → (∫⁻ x, f x ∂μ) ≤ ∫⁻ x, g x ∂μ) ∧
    (Measurable f → (∫⁻ x, c * f x ∂μ) = c * ∫⁻ x, f x ∂μ) ∧
    (c < ⊤ → (∫⁻ x, c * f x ∂μ) = c * ∫⁻ x, f x ∂μ) ∧
    (∫⁻ _ : A, (1:ℝ≥0∞) ∂μ) = μ univ :=
  ⟨fun h => lintegral_mono h,lintegral_const_mul c,fun h => lintegral_const_mul' c f h.ne,lintegral_one⟩

theorem powers (b c : ℝ≥0∞) (u v : ℝ) (n : ℕ) :
    (0 ≤ u → (b*c)^u = b^u*c^u ∧ (b ≤ c → b^u ≤ c^u)) ∧
    b^(u*v) = (b^u)^v ∧ b^(n:ℝ) = b^n ∧
    (0 < u → (0:ℝ≥0∞)^u = 0 ∧ (b^u < ⊤ ↔ b < ⊤)) :=
  ⟨fun h => ⟨ENNReal.mul_rpow_of_nonneg b c h,fun he => ENNReal.monotone_rpow_of_nonneg h he⟩,
    ENNReal.rpow_mul b u v,ENNReal.rpow_natCast b n,
    fun h => ⟨ENNReal.zero_rpow_of_pos h,ENNReal.rpow_lt_top_iff_of_pos h⟩⟩

theorem ofReal {d : ℝ} (hd : 0 ≤ d) (e : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ENNReal.ofReal (d*e) = ENNReal.ofReal d * ENNReal.ofReal e ∧
    (ENNReal.ofReal d)^u = ENNReal.ofReal (d^u) :=
  ⟨ENNReal.ofReal_mul hd,ENNReal.ofReal_rpow_of_nonneg hd hu⟩

end Curvature.Reduction.LocalBackground
