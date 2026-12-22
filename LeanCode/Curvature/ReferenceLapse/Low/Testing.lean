import Curvature.Analysis.DominatedNorm
import Curvature.Calculus.LapseEnergy.Tests
import Curvature.Geometry.GlobalChart.Leaf
import Curvature.Green.Energy
import Curvature.Green.Inverse
import Curvature.ReferenceLapse.Low.Cutoff
import Curvature.ReferenceLapse.Low.Energy
import Curvature.ReferenceLapse.Low.Length

/-!
# Testing the Green inverse with a cut function

For `st:a20-reference-potential:supremum`. The Green inverse is tested with `χu` and its weak
differential with the compact covector `χ du`. This gives the three terms of the TeX proof. The two
terms with `dχ` tend to zero as the radius of the cutoff grows, by Hölder at `(6,3,2)`.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.ReferenceLapse
open Elliptic.ReferenceLapse (Background.L₁ Background.cutoff_bounds)
open Harmonic (X laplacian volumeMeasure)
open Hilbert
open Hilbert.ManifoldEnergy (SobolevBound tests covector)
open Green (Source inverse pair CompactCovector SmoothCovector sharp)
open Green.LogLapse (gradient_pair_le)
open MetricWeights (Comparable)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] {χ u : M → ℝ}

theorem smooth_cut (hχ : ContMDiff I ℝ₀ ∞ χ) (hu : ContMDiff I ℝ₀ ∞ u) :
    SmoothCovector (fun x => χ x • mvfderiv I u x) := by
  intro c hc i
  have h (f : M → ℝ) (hf : ContMDiff I ℝ₀ ∞ f) : ContDiffOn ℝ ∞ (f ∘ c.symm) c.target :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hc))
  refine ((h χ hχ).mul (((h u hu).fderiv_of_isOpen c.open_target (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := Sobolev.axis i)))).congr fun y hy => ?_
  have he := mfderiv_comp y (hu.mdifferentiable (by simp) (c.symm y))
    ((contMDiffAt_symm_of_mem_maximalAtlas hc hy).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at he
  rw [he]
  rfl

theorem compact_cut (hχ : ContMDiff I ℝ₀ ∞ χ) (hu : ContMDiff I ℝ₀ ∞ u)
    (hs : IsCompact (tsupport χ ∩ tsupport u)) :
    CompactCovector (fun x => χ x • mvfderiv I u x) := by
  refine ⟨smooth_cut hχ hu,hs.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx => ⟨?_,?_⟩) ((isClosed_tsupport _).inter (isClosed_tsupport _)))⟩
  · refine subset_closure fun h => hx ?_
    change χ x • _ = 0
    rw [h,zero_smul]
  · by_contra hn
    have he := notMem_tsupport_iff_eventuallyEq.mp hn
    refine hx ?_
    change χ x • mvfderiv I u x = 0
    rw [show mvfderiv I u x = 0 from (he.mfderiv_eq («I» := I) (I' := ℝ₀)).trans
      (mvfderiv_const («I» := I) (0:ℝ)),smul_zero]

variable [IsManifold I ∞ M] {g : BilinearField I M} (hg : IsRiemannian I g)

theorem delta_cut (hχ : ContMDiff I ℝ₀ ∞ χ) (hu : ContMDiff I ℝ₀ ∞ u) (x : M) :
    Green.delta hg (fun x => χ x • mvfderiv I u x) x =
      χ x * laplacian hg u x + mvfderiv I χ x (gradient I g u x) := by
  haveI : Module.Finite ℝ (TangentSpace I x) := inferInstanceAs (Module.Finite ℝ X)
  have he : sharp g (fun x => χ x • mvfderiv I u x) = χ • gradient I g u := by
    funext y
    change (g y).inverse (χ y • mvfderiv I u y) = χ y • (g y).inverse (mvfderiv I u y)
    rw [map_smul]
  have hG : ContMDiff I (I).tangent 1 (T% (gradient I g u)) :=
    contMDiffOn_univ.mp (Harmonic.gradient_regular hg.toSmoothMetric isOpen_univ
      (hu.contMDiffOn.of_le (by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)))
  have h : (hg.toSmoothMetric.vectorDerivative (χ • gradient I g u) x).toLinearMap =
      (mvfderiv I χ x).toLinearMap.smulRight (gradient I g u x) +
        χ x • (hg.toSmoothMetric.vectorDerivative (gradient I g u) x).toLinearMap := by
    apply LinearMap.ext
    intro v
    let V : TangentField X M := fun _ => (v : X)
    exact hg.toSmoothMetric.cov_leibniz V ((hG x).mdifferentiableAt (by simp))
      (hχ.mdifferentiable (by simp) x)
  rw [Green.delta,he,SmoothMetric.divergence,h,map_add,map_smul,LinearMap.trace_smulRight,
    smul_eq_mul,add_comm]
  rfl

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {hg} {S : ℝ} (h : SobolevBound hg S) (s : Source hg)

local notation "ν" => volumeMeasure hg
set_option quotPrecheck false in
local notation "U" => (inverse h s).value
set_option quotPrecheck false in
local notation "dU" => (inverse h s).differential

/-- The pairing with the weak differential of the inverse. -/
theorem pair_le (f : M → ℝ) (x : M) :
    |pair g (covector (inverse h s)) (mvfderiv I f) x| ≤ ‖dU x‖ * hg.differentialNorm f x := by
  rw [Green.Energy.pointwise_pair]
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [Green.Energy.coords_norm,Green.LapseEnergy.energy_length hg]

/-- The identity obtained by testing the inverse with `χu` and its differential with `χ du`. -/
theorem cut_identity (hχ : ContMDiff I ℝ₀ ∞ χ) (hc : HasCompactSupport χ)
    (hu : ContMDiff I ℝ₀ ∞ u) :
    Integrable (fun x => U x * (χ x * laplacian hg u x)) ν ∧
    Integrable (fun x => U x * mvfderiv I χ x (gradient I g u x)) ν ∧
    Integrable (fun x => u x * pair g (covector (inverse h s)) (mvfderiv I χ) x) ν ∧
    (∫ x, s x * (χ x * u x) ∂ν) = -(∫ x, U x * (χ x * laplacian hg u x) ∂ν) -
      (∫ x, U x * mvfderiv I χ x (gradient I g u x) ∂ν) +
      ∫ x, u x * pair g (covector (inverse h s)) (mvfderiv I χ) x ∂ν := by
  haveI : IsLocallyFiniteMeasure ν := (hg.toSmoothMetric.volumeMeasure_properties
    (EuclideanSpace.basisFun (Fin 3) ℝ)).1
  haveI : ENNReal.HolderConjugate 6 (6/5) :=
    ENNReal.HolderConjugate.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have h₁ := compact_cut hχ hu (hc.isCompact.inter_right (isClosed_tsupport u))
  have h₂ := compact_cut hu hχ (hc.isCompact.inter_left (isClosed_tsupport u))
  obtain ⟨i₁,i₂,e₁⟩ := Green.Energy.parts h (inverse h s) h₁
  have i₃ := (Green.Energy.pair_bounds (inverse h s) h₂).1
  have cL : Continuous fun x => χ x * laplacian hg u x := by
    have hG : ContMDiff I (I).tangent 1 (T% (gradient I g u)) :=
      contMDiffOn_univ.mp (Harmonic.gradient_regular hg.toSmoothMetric isOpen_univ
        (hu.contMDiffOn.of_le (by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)))
    exact hχ.continuous.mul (hg.toSmoothMetric.divergence_continuous hG)
  have j₁ : Integrable (fun x => U x * (χ x * laplacian hg u x)) ν :=
    (Lp.memLp U).integrable_mul (cL.memLp_of_hasCompactSupport hc.mul_right (p := 6/5))
  have j₂ : Integrable (fun x => U x * mvfderiv I χ x (gradient I g u x)) ν := by
    refine (i₂.sub j₁).congr (.of_forall fun x => ?_)
    change U x * Green.delta hg _ x - U x * _ = _
    rw [delta_cut hg hχ hu]
    ring
  have e₂ : (∫ x, U x * Green.delta hg (fun x => χ x • mvfderiv I u x) x ∂ν) =
      (∫ x, U x * (χ x * laplacian hg u x) ∂ν) +
        ∫ x, U x * mvfderiv I χ x (gradient I g u x) ∂ν := by
    rw [← integral_add j₁ j₂]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change U x * Green.delta hg _ x = _
    rw [delta_cut hg hχ hu]
    ring
  let t : tests M := ⟨χ*u,hχ.mul hu,hc.mul_right⟩
  have e₃ := Green.inverse_test h s t
  have hp (x : M) : pair g (covector (inverse h s)) (mvfderiv I t.val) x =
      pair g (covector (inverse h s)) (fun x => χ x • mvfderiv I u x) x +
        pair g (covector (inverse h s)) (fun x => u x • mvfderiv I χ x) x := by
    change covector (inverse h s) x ((g x).inverse (mvfderiv I (χ*u) x)) =
      covector (inverse h s) x ((g x).inverse (χ x • mvfderiv I u x)) +
        covector (inverse h s) x ((g x).inverse (u x • mvfderiv I χ x))
    rw [mvfderiv_mul (hχ.mdifferentiable (by simp) x) (hu.mdifferentiable (by simp) x),
      map_add,map_add]
  have hq (x : M) : pair g (covector (inverse h s)) (fun x => u x • mvfderiv I χ x) x =
      u x * pair g (covector (inverse h s)) (mvfderiv I χ) x := by
    change covector (inverse h s) x ((g x).inverse (u x • mvfderiv I χ x)) =
      u x * covector (inverse h s) x ((g x).inverse (mvfderiv I χ x))
    rw [map_smul,map_smul,smul_eq_mul]
  have e₄ := integral_congr_ae (μ := ν) (.of_forall hq)
  simp_rw [hp] at e₃
  rw [integral_add i₁ i₃,e₁,e₂,e₄] at e₃
  refine ⟨j₁,j₂,i₃.congr (.of_forall hq),e₃.symm.trans ?_⟩
  ring

omit [T2Space M] in
/-- The two error terms tend to zero with the radius of the cutoff. -/
theorem cutoff_error (hg : IsRiemannian I g) (c : Diffeomorph I I M X ∞) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hc : Comparable (GlobalChart.metric g c) Λ) {F G : M → ℝ} (hF : MemLp F 6 ν)
    (hG : MemLp G 2 ν) :
    (∀ m : ℕ, Integrable (fun x => |F x| * hg.differentialNorm (cutoff c (m+1)) x * |G x|) ν) ∧
    Tendsto (fun m : ℕ => ∫ x, |F x| * hg.differentialNorm (cutoff c (m+1)) x * |G x| ∂ν)
      atTop (𝓝 0) := by
  let A (m : ℕ) : Set M := {x | (m+1:ℝ) ≤ ‖c x‖}
  have mA (m) : MeasurableSet (A m) :=
    (isClosed_le continuous_const c.continuous.norm).measurableSet
  have hA : ∀ᵐ x ∂ν, ∀ᶠ m in atTop, x ∉ A m := .of_forall fun x => by
    filter_upwards [eventually_ge_atTop ⌈‖c x‖⌉₊] with m hm hx
    have h₁ : ‖c x‖ ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
    have h₂ : (m+1:ℝ) ≤ ‖c x‖ := hx
    linarith
  obtain ⟨hI,ht,-⟩ := DominatedNorm.tails (by norm_num) (by simp) hG mA hA
  let L := √Λ * Background.L₁
  let V := Λ ^ (3/2:ℝ) * volume.real (Metric.ball (0 : X) 1)
  have hp := zero_lt_one.trans_le hΛ
  have hL : 0 ≤ L := mul_nonneg (Real.sqrt_nonneg _)
    (zero_le_one.trans Background.cutoff_bounds.1)
  have hV : 0 ≤ V := by unfold V; positivity
  let D (m : ℕ) := hg.differentialNorm (cutoff c (m+1:ℝ))
  have cD (m) : Continuous (D m) :=
    hg.continuous_differentialNorm ((cutoff_smooth c _).of_le (by simp))
  have bD (m : ℕ) : eLpNorm (D m) 3 ν ≤ ENNReal.ofReal (3 * L * V ^ (1/3:ℝ)) := by
    have hρ : (0:ℝ) < m+1 := by positivity
    let E : Set M := {x | ‖c x‖ < 3 * (m+1:ℝ)}
    have hE : Function.support (D m) ⊆ E := by
      intro x hx
      by_contra hn
      have hn' : 3 * (m+1:ℝ) ≤ ‖c x‖ := not_lt.mp hn
      have he : cutoff c (m+1:ℝ) =ᶠ[𝓝 x] fun _ => 0 := by
        have ho : IsOpen {q : M | 2 * (m+1:ℝ) < ‖c q‖} :=
          isOpen_lt continuous_const c.continuous.norm
        filter_upwards [ho.mem_nhds (show 2 * (m+1:ℝ) < ‖c x‖ by linarith)] with q hq
        exact cutoff_zero c hρ (le_of_lt hq)
      refine hx ?_
      change hg.differentialNorm (cutoff c (m+1:ℝ)) x = 0
      have hz := differentialNorm_scale hg (a := cutoff c (m+1:ℝ)) (b := cutoff c (m+1:ℝ))
        (c := 0) (x := x) fun v => by
          rw [show mvfderiv I (cutoff c (m+1:ℝ)) x = 0 from
            (he.mfderiv_eq («I» := I) (I' := ℝ₀)).trans (mvfderiv_const («I» := I) (0:ℝ))]
          simp
      rw [hz,abs_zero,zero_mul]
    rw [← eLpNorm_restrict_eq_of_support_subset hE]
    refine (eLpNorm_le_of_ae_bound (C := L/(m+1)) (.of_forall fun x => ?_)).trans ?_
    · rw [Real.norm_of_nonneg (hg.differentialNorm_nonneg _ x)]
      exact cutoff_deriv c hg hΛ hc hρ x
    · rw [Measure.restrict_apply_univ]
      refine (mul_le_mul_left (ENNReal.rpow_le_rpow (ball_measure c hg hΛ hc
        (by positivity : (0:ℝ) ≤ 3 * (m+1))) (by positivity)) _).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h₃ : ((3 * (m+1:ℝ)) ^ 3) ^ (1/3:ℝ) = 3 * (m+1) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
        norm_num
      norm_num only [ENNReal.toReal_ofNat]
      rw [Real.mul_rpow hV (by positivity)]
      norm_num only at h₃ ⊢
      rw [h₃]
      field_simp
  have mD (m) : MemLp (D m) 3 ν :=
    ⟨(cD m).aestronglyMeasurable,(bD m).trans_lt ENNReal.ofReal_lt_top⟩
  have t₃ : (6:ℝ≥0∞)⁻¹ + 3⁻¹ = 2⁻¹ := by
    refine (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp ?_
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  have he (m : ℕ) (x : M) : |F x| * D m x * |G x| = |F x| * D m x * ‖(A m).indicator G x‖ := by
    by_cases hx : x ∈ A m
    · rw [indicator_of_mem hx,Real.norm_eq_abs]
    · have h₀ : D m x = 0 := cutoff_deriv_zero c hg (by positivity) (lt_of_not_ge hx)
      rw [h₀]
      ring
  have hb (m : ℕ) := integral_mul_le ENNReal.inv_two_add_inv_two (N_mul t₃ hF.abs (mD m)).1
    (hI m).norm (fun x => mul_nonneg (abs_nonneg _) (hg.differentialNorm_nonneg _ x))
    fun x => norm_nonneg _
  have hN (m : ℕ) : N ν 2 (fun x => ‖(A m).indicator G x‖) = N ν 2 ((A m).indicator G) := by
    unfold N
    rw [eLpNorm_norm]
  refine ⟨fun m => (hb m).1.congr (.of_forall fun x => (he m x).symm),?_⟩
  have hl : Tendsto (fun m : ℕ => N ν 6 (fun x => |F x|) * (3 * L * V ^ (1/3:ℝ)) *
      N ν 2 ((A m).indicator G)) atTop (𝓝 0) := by
    have h₁ := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht).const_mul
      (N ν 6 (fun x => |F x|) * (3 * L * V ^ (1/3:ℝ)))
    rw [ENNReal.toReal_zero,mul_zero] at h₁
    exact h₁
  refine squeeze_zero (fun m => integral_nonneg fun x => mul_nonneg (mul_nonneg (abs_nonneg _)
    (hg.differentialNorm_nonneg _ x)) (abs_nonneg _)) (fun m => ?_) hl
  rw [integral_congr_ae (.of_forall (he m))]
  refine (hb m).2.trans ?_
  rw [hN]
  refine mul_le_mul_of_nonneg_right ((N_mul t₃ hF.abs (mD m)).2.trans ?_) (N_nonneg _)
  exact mul_le_mul_of_nonneg_left (N_le (by positivity) (bD m)) (N_nonneg _)

end Curvature.ReferenceLapse
