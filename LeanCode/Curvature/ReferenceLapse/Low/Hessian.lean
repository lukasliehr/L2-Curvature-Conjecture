import Curvature.Green.LogLapse.Energy.Data
import Curvature.Measure.Divergence
import Curvature.ReferenceLapse.Low.Bochner
import Curvature.ReferenceLapse.Low.Cutoff
import Curvature.ReferenceLapse.Low.Energy

/-!
# The Hessian energy of the lapse

For `st:fd154-2:lapse-gradient`. The pointwise Bochner inequality is tested with the square of a
compactly supported cutoff and integrated by parts. The resulting norms satisfy the quadratic
inequality of `Low.Energy`, so the cut Hessian has a second norm of size `G(Λ)η` uniformly in the
radius of the cutoff, and Fatou removes the cutoff.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.ReferenceLapse
open Elliptic.ReferenceLapse (Background.L₁ Background.cutoff_bounds)
open Harmonic (X laplacian volumeMeasure)
open Green.LogLapse (K V dK R P gradient_pair_le df_bound continuous_K continuous_dK continuous_R
  continuous_P continuous_z)
open MetricWeights (Comparable)
open Sobolev (S₃)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
local notation "b₀" => Initial.basis
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {n χ : M → ℝ} {k : Tensor.Field X M 0 2}
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The norm `‖k‖_{H¹} = (‖k‖₂² + ‖∇k‖₂²)^(1/2)` of a two-tensor on the leaf. -/
def tensorH1 (k : Tensor.Field X M 0 2) : ℝ≥0∞ :=
  (eLpNorm (K hg k) 2 (volumeMeasure hg) ^ 2 + eLpNorm (dK hg k) 2 (volumeMeasure hg) ^ 2) ^
    (1/2:ℝ)

theorem tensorH1_bounds (k : Tensor.Field X M 0 2) :
    eLpNorm (K hg k) 2 (volumeMeasure hg) ≤ tensorH1 hg k ∧
      eLpNorm (dK hg k) 2 (volumeMeasure hg) ≤ tensorH1 hg k := by
  have h (a : ℝ≥0∞) : a = (a^2) ^ (1/2:ℝ) := by
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  constructor
  · conv_lhs => rw [h (eLpNorm (K hg k) 2 (volumeMeasure hg))]
    exact ENNReal.rpow_le_rpow le_self_add (by norm_num)
  · conv_lhs => rw [h (eLpNorm (dK hg k) 2 (volumeMeasure hg))]
    exact ENNReal.rpow_le_rpow le_add_self (by norm_num)

local notation "ν" => volumeMeasure hg
local notation "zz" => hg.differentialNorm n

omit [ChartedSpace X M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] in
theorem compact_of_zero {F : M → ℝ} (hs : HasCompactSupport χ) (h : ∀ x, χ x = 0 → F x = 0) :
    HasCompactSupport F := hs.mono fun x hx h₀ => hx (h x h₀)

/-- Integration by parts against the square of a compactly supported function. -/
theorem test_square [T2Space M] {f : M → ℝ} (hf : ContMDiff I ℝ₀ ∞ f) (hχ : ContMDiff I ℝ₀ ∞ χ)
    (hs : HasCompactSupport χ) (hr : ∀ x, 0 ≤ χ x) :
    Integrable (fun x => χ x * χ x * laplacian hg f x) ν ∧
    Integrable (fun x => 2 * (χ x * hg.differentialNorm χ x * hg.differentialNorm f x)) ν ∧
    (∫ x, χ x * χ x * laplacian hg f x ∂ν) ≤
      ∫ x, 2 * (χ x * hg.differentialNorm χ x * hg.differentialNorm f x) ∂ν := by
  haveI : IsLocallyFiniteMeasure ν := (hg.toSmoothMetric.volumeMeasure_properties b₃).1
  have hV : ContMDiff I (I).tangent 1 (T% (gradient I g f)) :=
    contMDiffOn_univ.mp (Harmonic.gradient_regular hg.toSmoothMetric isOpen_univ
      (hf.contMDiffOn.of_le (by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)))
  obtain ⟨i₁,i₂,e₁⟩ := hg.toSmoothMetric.global_parts b₃ hV ((hχ.mul hχ).of_le (by simp))
    ((hs.mul_right (f' := χ)).inter_right isClosed_closure)
  have cχ := hg.continuous_differentialNorm (hχ.of_le (by simp))
  have cf := hg.continuous_differentialNorm (hf.of_le (by simp))
  have j : Integrable (fun x => 2 * (χ x * hg.differentialNorm χ x * hg.differentialNorm f x)) ν :=
    (((hχ.continuous.mul cχ).mul cf).integrable_of_hasCompactSupport
      ((hs.mul_right (f' := hg.differentialNorm χ)).mul_right
        (f' := hg.differentialNorm f))).const_mul 2
  refine ⟨i₁,j,?_⟩
  rw [show (∫ x, χ x * χ x * laplacian hg f x ∂ν) = _ from e₁,← integral_neg]
  refine integral_mono i₂.neg j fun x => ?_
  have hd := differentialNorm_mul hg (hχ.mdifferentiable (by simp) x)
    (hχ.mdifferentiable (by simp) x)
  rw [abs_of_nonneg (hr x)] at hd
  refine (neg_le_abs _).trans ((gradient_pair_le hg _ f x).trans
    ((mul_le_mul_of_nonneg_right hd (hg.differentialNorm_nonneg f x)).trans_eq ?_))
  ring

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
/-- The pointwise inequality before integration. -/
theorem cut_pointwise (hk : Tensor.RegularOn b₀ ∞ k univ) (hn : ContMDiff I ℝ₀ ∞ n)
    (h₀ : ∀ x, n x ∈ Icc (0:ℝ) 1) (he : ∀ x, laplacian hg n x = V hg k x * n x)
    (hr : ∀ x, χ x ∈ Icc (0:ℝ) 1) (x : M) : (χ x * P hg n x) ^ 2 ≤
      (1/2:ℝ) * (χ x * χ x * laplacian hg (fun y => zz y ^ 2) x) +
        (R hg x * (χ x * zz x) ^ 2 + 2 * ((χ x * zz x * K hg k x) * dK hg k x)) := by
  obtain ⟨h₁,h₂⟩ := hr x
  have hz := hg.differentialNorm_nonneg n x
  have hK : 0 ≤ K hg k x := Real.sqrt_nonneg _
  have hD : 0 ≤ dK hg k x := Real.sqrt_nonneg _
  have hb := mul_le_mul_of_nonneg_left (bochner_lower hg hk hn h₀ he x) (mul_nonneg h₁ h₁)
  have hq : χ x * χ x * (2 * zz x * K hg k x * dK hg k x) ≤
      χ x * (2 * zz x * K hg k x * dK hg k x) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left h₁ h₂) (by positivity)
  linarith only [hb,hq]

/-- The Bochner inequality tested with the square of a cutoff. -/
theorem cut_energy [T2Space M] (hk : Tensor.RegularOn b₀ ∞ k univ) (hn : ContMDiff I ℝ₀ ∞ n)
    (h₀ : ∀ x, n x ∈ Icc (0:ℝ) 1) (he : ∀ x, laplacian hg n x = V hg k x * n x)
    (hχ : ContMDiff I ℝ₀ ∞ χ) (hs : HasCompactSupport χ) (hr : ∀ x, χ x ∈ Icc (0:ℝ) 1) :
    (∫ x, (χ x * P hg n x) ^ 2 ∂ν) ≤
      2 * (∫ x, (hg.differentialNorm χ x * zz x) * (χ x * P hg n x) ∂ν) +
        ((∫ x, R hg x * (χ x * zz x) ^ 2 ∂ν) +
        2 * (∫ x, (χ x * zz x * K hg k x) * dK hg k x ∂ν)) := by
  haveI : IsLocallyFiniteMeasure ν := (hg.toSmoothMetric.volumeMeasure_properties b₃).1
  have H := Length.gradient hg hn
  have hc : Continuous χ := hχ.continuous
  have cz : Continuous zz := continuous_z hg hn
  have cP := continuous_P hg hn
  have cχ : Continuous (hg.differentialNorm χ) :=
    hg.continuous_differentialNorm (hχ.of_le (by simp))
  obtain ⟨i₁,i₂,e₁⟩ := test_square hg H.smooth hχ hs fun x => (hr x).1
  have j₁ : Integrable (fun x => (χ x * P hg n x) ^ 2) ν :=
    ((hc.mul cP).pow 2).integrable_of_hasCompactSupport
      (compact_of_zero hs fun x hx => by simp [hx])
  have j₂ : Integrable (fun x => R hg x * (χ x * zz x) ^ 2) ν :=
    ((continuous_R hg).mul ((hc.mul cz).pow 2)).integrable_of_hasCompactSupport
      (compact_of_zero hs fun x hx => by simp [hx])
  have j₃ : Integrable (fun x => (χ x * zz x * K hg k x) * dK hg k x) ν :=
    (((hc.mul cz).mul (continuous_K hg hk)).mul
      (continuous_dK hg hk)).integrable_of_hasCompactSupport
        (compact_of_zero hs fun x hx => by simp [hx])
  have j₄ : Integrable (fun x => (hg.differentialNorm χ x * zz x) * (χ x * P hg n x)) ν :=
    ((cχ.mul cz).mul (hc.mul cP)).integrable_of_hasCompactSupport
      (compact_of_zero hs fun x hx => by simp [hx])
  refine integral_combine j₁ i₁ j₂ j₃ j₄ i₂ (cut_pointwise hg hk hn h₀ he hr) (fun x => ?_) e₁
  have hm := mul_le_mul_of_nonneg_left (H.deriv x)
    (mul_nonneg (hr x).1 (hg.differentialNorm_nonneg χ x))
  change _ ≤ _ * (2 * zz x * P hg n x) at hm
  linarith only [hm]

/-- The constant `G(Λ)`. -/
def gradientFactor (Λ : ℝ) : ℝ := energyFactor (S₃ * Λ ^ (3/2:ℝ)) (√Λ * Background.L₁)

theorem one_le_sobolev {Λ : ℝ} (hΛ : 1 ≤ Λ) : 1 ≤ S₃ * Λ ^ (3/2:ℝ) := by
  have h₁ : (1:ℝ) ≤ Λ ^ (3/2:ℝ) := Real.one_le_rpow hΛ (by norm_num)
  have h₂ : 1 ≤ S₃ := by
    unfold S₃
    rw [le_div_iff₀ (by positivity),one_mul]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  exact one_le_mul_of_one_le_of_one_le h₂ h₁

theorem one_le_gradientFactor {Λ : ℝ} (hΛ : 1 ≤ Λ) : 1 ≤ gradientFactor Λ := by
  have hS := zero_lt_one.trans_le (one_le_sobolev hΛ)
  have hL := zero_lt_one.trans_le Background.cutoff_bounds.1
  unfold gradientFactor energyFactor
  have : 0 ≤ 4 * (√Λ * Background.L₁) + (S₃ * Λ ^ (3/2:ℝ))^3 * (1+√Λ * Background.L₁)^3 +
    4 * (S₃ * Λ ^ (3/2:ℝ))^2 * (1+√Λ * Background.L₁) := by positivity
  linarith

variable (c : Diffeomorph I I M X ∞) {Λ η ρ : ℝ} (hΛ : 1 ≤ Λ)
    (hc : Comparable (GlobalChart.metric g c) Λ) (hη : η ∈ Icc (0:ℝ) 1)
include hΛ hc hη

/-- The cut Hessian has size `G(Λ)η`, uniformly in the radius. -/
theorem cut_hessian (hk : Tensor.RegularOn b₀ ∞ k univ) (hn : ContMDiff I ℝ₀ ∞ n)
    (h₀ : ∀ x, n x ∈ Icc (0:ℝ) 1) (he : ∀ x, laplacian hg n x = V hg k x * n x)
    (hR : eLpNorm (R hg) 2 ν ≤ 1) (hK : tensorH1 hg k ≤ ENNReal.ofReal η)
    (hd : eLpNorm zz 2 ν ≤ ENNReal.ofReal η) (hρ : 1 ≤ ρ) :
    eLpNorm (fun x => cutoff c ρ x * P hg n x) 2 ν ≤ ENNReal.ofReal (gradientFactor Λ * η) := by
  letI := GlobalChart.hausdorff c
  haveI : IsLocallyFiniteMeasure ν := (hg.toSmoothMetric.volumeMeasure_properties b₃).1
  have hρ₀ := zero_lt_one.trans_le hρ
  have hη₀ := hη.1
  have hS := one_le_sobolev hΛ
  have hL := zero_lt_one.trans_le Background.cutoff_bounds.1
  set S := S₃ * Λ ^ (3/2:ℝ)
  set L := √Λ * Background.L₁ with hLdef
  have hL₀ : 0 ≤ L := by positivity
  set χ := cutoff c ρ
  have hχ : ContMDiff I ℝ₀ ∞ χ := cutoff_smooth c ρ
  have hs : HasCompactSupport χ := cutoff_compact c hρ₀
  have hr : ∀ x, χ x ∈ Icc (0:ℝ) 1 := cutoff_range c ρ
  have hdχ (x : M) : hg.differentialNorm χ x ≤ L :=
    (cutoff_deriv c hg hΛ hc hρ₀ x).trans (div_le_self hL₀ hρ)
  have H := Length.gradient hg hn
  have Hk := Length.tensor hg hk
  have cz : Continuous zz := continuous_z hg hn
  have cP := continuous_P hg hn
  have cK := continuous_K hg hk
  have cD := continuous_dK hg hk
  have cχ : Continuous (hg.differentialNorm χ) :=
    hg.continuous_differentialNorm (hχ.of_le (by simp))
  have nz (x : M) : 0 ≤ zz x := hg.differentialNorm_nonneg n x
  have nP (x : M) : 0 ≤ P hg n x := Real.sqrt_nonneg _
  have nK (x : M) : 0 ≤ K hg k x := Real.sqrt_nonneg _
  have nD (x : M) : 0 ≤ dK hg k x := Real.sqrt_nonneg _
  have nR (x : M) : 0 ≤ R hg x := Real.sqrt_nonneg _
  -- the four cut functions
  let Q : M → ℝ := fun x => χ x * P hg n x
  let a : M → ℝ := fun x => χ x * zz x
  let e : M → ℝ := fun x => hg.differentialNorm χ x * zz x
  have mQ (p : ℝ≥0∞) : MemLp Q p ν := (hχ.continuous.mul cP).memLp_of_hasCompactSupport hs.mul_right
  have ma (p : ℝ≥0∞) : MemLp a p ν := (hχ.continuous.mul cz).memLp_of_hasCompactSupport hs.mul_right
  have me : MemLp e 2 ν := (cχ.mul cz).memLp_of_hasCompactSupport
    ((hg.differentialNorm_compactSupport hs).mul_right)
  have mz : MemLp zz 2 ν := ⟨cz.aestronglyMeasurable,hd.trans_lt ENNReal.ofReal_lt_top⟩
  have mR : MemLp (R hg) 2 ν := ⟨(continuous_R hg).aestronglyMeasurable,hR.trans_lt (by simp)⟩
  have mK : MemLp (K hg k) 2 ν := ⟨cK.aestronglyMeasurable,
    ((tensorH1_bounds hg k).1.trans hK).trans_lt ENNReal.ofReal_lt_top⟩
  have mD : MemLp (dK hg k) 2 ν := ⟨cD.aestronglyMeasurable,
    ((tensorH1_bounds hg k).2.trans hK).trans_lt ENNReal.ofReal_lt_top⟩
  have bz : N ν 2 zz ≤ η := N_le hη₀ hd
  have bR : N ν 2 (R hg) ≤ 1 := N_le zero_le_one (by simpa using hR)
  have bK : N ν 2 (K hg k) ≤ η := N_le hη₀ ((tensorH1_bounds hg k).1.trans hK)
  have bD : N ν 2 (dK hg k) ≤ η := N_le hη₀ ((tensorH1_bounds hg k).2.trans hK)
  have ba : N ν 2 a ≤ η := N_le hη₀ ((eLpNorm_mono fun x => by
    rw [Real.norm_of_nonneg (mul_nonneg (hr x).1 (nz x)),Real.norm_of_nonneg (nz x)]
    exact mul_le_of_le_one_left (nz x) (hr x).2).trans hd)
  have be : N ν 2 e ≤ L * η := by
    refine N_le (by positivity) ((eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := L) (g := zz)
      (.of_forall fun x => ?_) 2).trans ?_)
    · rw [Real.norm_of_nonneg (mul_nonneg (hg.differentialNorm_nonneg χ x) (nz x)),
        Real.norm_of_nonneg (nz x)]
      exact mul_le_mul_of_nonneg_right (hdχ x) (nz x)
    · rw [ENNReal.ofReal_mul hL₀]
      exact mul_le_mul_right hd _
  -- the two Sobolev bounds
  have hK₆ := Hk.six c hΛ hc (.inl mK.2)
  have mK₆ : MemLp (K hg k) 6 ν := ⟨cK.aestronglyMeasurable,
    hK₆.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top mD.2)⟩
  have bK₆ : N ν 6 (K hg k) ≤ S * η := by
    refine N_le (by positivity) (hK₆.trans ?_)
    rw [ENNReal.ofReal_mul (zero_le_one.trans hS)]
    exact mul_le_mul_right ((tensorH1_bounds hg k).2.trans hK) _
  obtain ⟨mK₃,bK₃⟩ := N_three mK mK₆ (by positivity : 0 ≤ S * η)
    (bK.trans (le_mul_of_one_le_left hη₀ hS)) bK₆
  have ha₆ := (H.cut hχ fun x => (hr x).1).six c hΛ hc (.inl (ma 2).2)
  have ba₆ : N ν 6 a ≤ S * (N ν 2 Q + N ν 2 e) := by
    have hq : 0 ≤ N ν 2 Q + N ν 2 e := add_nonneg (N_nonneg _) (N_nonneg _)
    refine N_le (by positivity) (ha₆.trans ?_)
    rw [ENNReal.ofReal_mul (zero_le_one.trans hS)]
    refine mul_le_mul_right ?_ _
    rw [ENNReal.ofReal_add (N_nonneg _) (N_nonneg _),← eLpNorm_eq (mQ 2),← eLpNorm_eq me,add_comm]
    exact eLpNorm_add_le me.1 (mQ 2).1 one_le_two
  -- the products
  have t₂ : (2:ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := ENNReal.inv_two_add_inv_two
  have t₃ : (6:ℝ≥0∞)⁻¹ + 3⁻¹ = 2⁻¹ := by
    refine (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp ?_
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  obtain ⟨ms,bs⟩ := N_square (ma 2) (ma 6) fun x => mul_nonneg (hr x).1 (nz x)
  have p₁ := (integral_mul_le t₂ me (mQ 2)
    (fun x => mul_nonneg (hg.differentialNorm_nonneg χ x) (nz x))
    fun x => mul_nonneg (hr x).1 (nP x)).2
  have p₂ := (integral_mul_le t₂ mR ms nR fun x => sq_nonneg _).2
  obtain ⟨m₃,b₃'⟩ := N_mul t₃ (ma 6) mK₃
  have p₃ := (integral_mul_le t₂ m₃ mD (fun x => mul_nonneg (mul_nonneg (hr x).1 (nz x)) (nK x))
    nD).2
  have hE := cut_energy hg hk hn h₀ he hχ hs hr
  have hQ₀ : 0 ≤ N ν 2 Q := N_nonneg _
  have he₀ : 0 ≤ N ν 2 e := N_nonneg _
  have hW₀ : 0 ≤ N ν 2 Q + N ν 2 e := add_nonneg hQ₀ he₀
  have hS₀ := zero_le_one.trans hS
  have hx : N ν 2 Q ≤ energyFactor S L * η := by
    refine quadratic (W := N ν 2 Q + N ν 2 e) (D := N ν 2 fun x => a x ^ 2) hS hL₀ hη
      (add_le_add le_rfl be) hW₀ (bs.trans ?_) ?_
    · exact mul_le_mul ba (pow_le_pow_left₀ (N_nonneg _) ba₆ 3) (pow_nonneg (N_nonneg _) 3) hη₀
    · rw [N_sq (mQ 2)]
      have q₁ : N ν 2 e * N ν 2 Q ≤ L*η * N ν 2 Q := mul_le_mul_of_nonneg_right be hQ₀
      have q₂ : N ν 2 (R hg) * N ν 2 (fun x => a x ^ 2) ≤ N ν 2 fun x => a x ^ 2 :=
        mul_le_of_le_one_left (N_nonneg _) bR
      have q₃ : N ν 2 (fun x => a x * K hg k x) * N ν 2 (dK hg k) ≤
          S * (N ν 2 Q + N ν 2 e) * (S*η) * η := by
        refine mul_le_mul (b₃'.trans ?_) bD (N_nonneg _) (by positivity)
        exact mul_le_mul ba₆ bK₃ (N_nonneg _) (by positivity)
      linarith only [hE,p₁,p₂,p₃,q₁,q₂,q₃]
  exact (eLpNorm_eq (mQ 2)).trans_le (ENNReal.ofReal_le_ofReal hx)

/-- The bound for the whole Hessian. -/
theorem hessian_bound (hk : Tensor.RegularOn b₀ ∞ k univ) (hn : ContMDiff I ℝ₀ ∞ n)
    (h₀ : ∀ x, n x ∈ Icc (0:ℝ) 1) (he : ∀ x, laplacian hg n x = V hg k x * n x)
    (hR : eLpNorm (R hg) 2 ν ≤ 1) (hK : tensorH1 hg k ≤ ENNReal.ofReal η)
    (hd : eLpNorm zz 2 ν ≤ ENNReal.ofReal η) :
    eLpNorm (P hg n) 2 ν ≤ ENNReal.ofReal (gradientFactor Λ * η) := by
  have cP := continuous_P hg hn
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (f := fun m : ℕ => fun x => cutoff c (m+1) x * P hg n x)
    (fun m => ((cutoff_smooth c _).continuous.mul cP).aestronglyMeasurable) (P hg n)
    (.of_forall fun x => ?_)).trans ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [cutoff_limit c x] with m hm
    rw [hm,one_mul]
  · refine (liminf_le_liminf (.of_forall fun m => cut_hessian hg c hΛ hc hη hk hn h₀ he hR hK hd
      (le_add_of_nonneg_left (Nat.cast_nonneg m)))).trans_eq (liminf_const _)

end Curvature.ReferenceLapse
