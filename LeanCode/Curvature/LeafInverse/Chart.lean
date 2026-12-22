import Curvature.Geometry.GlobalChart.Leaf
import Curvature.Green.Weak
import Curvature.LeafInverse.Euclidean.Potential
import Curvature.ReferenceLapse.Differentiated.Push

/-!
# Weak differentials in a global chart

For the elliptic lemmas on a leaf in Part 17. In a global chart `z` the components of a weak
differential form the weak gradient of the coordinate function. All `L^p` norms agree up to the
factor `Λ²` of the metric comparison. The pairing of covectors is a matrix product with `g⁻¹`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Matrix Topology
noncomputable section

namespace Curvature.LeafInverse
open Elliptic.Flat (grad)
open Green (Covector WeakDifferential CovectorLocalLp LocalLp covectorLength entries sharp)
open Harmonic (X volumeMeasure)
open MetricWeights (Comparable matrix weight)
open GlobalChart (metric)
open ReferenceLapse (push push_metric push_action form_matrix)
open Sobolev (HasWeakGradient axis)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] {g : BilinearField I M}
    (z : Diffeomorph I I M X ∞) {Λ : ℝ}

/-- The global chart as an element of the maximal atlas. -/
def globalChart : OpenPartialHomeomorph M X := z.toHomeomorph.toOpenPartialHomeomorph

theorem globalChart_atlas [IsManifold I ∞ M] : globalChart z ∈ maximalAtlas I ∞ M :=
  (mem_maximalAtlas_iff_contMDiffOn _).mpr ⟨z.contMDiff.contMDiffOn,z.symm.contMDiff.contMDiffOn⟩

/-- The components of a covector field in the global chart. -/
def coords (q : Covector M) : X → X := entries (globalChart z) q

theorem coords_apply (q : Covector M) (x : X) (i : Fin 3) :
    coords z q x i = q (z.symm x) (mfderiv I I z.symm x (axis i)) := rfl

/-- The components of an exact covector are the partial derivatives. -/
theorem coords_differential {φ : M → ℝ} (hφ : ContMDiff I ℝ₀ ∞ φ) :
    coords z (mvfderiv I φ) = grad (φ ∘ z.symm) := by
  funext x
  ext i
  have h := mfderiv_comp x (hφ.mdifferentiable (by simp) (z.symm x))
    (z.symm.mdifferentiable (by simp) x)
  rw [mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun h (axis i)).symm

variable [IsManifold I ∞ M] (hg : IsRiemannian I g)

include hg

/-- The two lengths of a covector are comparable. -/
theorem coords_bounds (hΛ : 1 ≤ Λ) (h : Comparable (metric g z) Λ) (q : Covector M) (x : X) :
    ‖coords z q x‖ ≤ √Λ * covectorLength g q (z.symm x) ∧
      covectorLength g q (z.symm x) ≤ √Λ * ‖coords z q x‖ := by
  have hp := zero_lt_one.trans_le hΛ
  have hc : Green.Comparison g (globalChart z) univ Λ := ⟨subset_univ _,hΛ,fun x _ v => h x v⟩
  have hb := hc.covector hg (globalChart_atlas z) (y := x)
    ⟨z.symm x,mem_univ _,z.apply_symm_apply x⟩ q
  have hl : 0 ≤ covectorLength g q (z.symm x) := Real.sqrt_nonneg _
  constructor
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,Real.sq_sqrt hp.le]
    exact (inv_mul_le_iff₀ hp).mp hb.1
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,Real.sq_sqrt hp.le]
    exact hb.2

omit hg [IsManifold I ∞ M] in
/-- The differential of the inverse chart inverts the push-forward. -/
theorem symm_push (A : ∀ p : M, TangentSpace I p) (x : X) :
    (mfderiv I I z.symm x (push z A x) : X) = (A (z.symm x) : X) := by
  have key (p : M) (x : X) (h : z p = x) (v : X) :
      (mfderiv I I z.symm x (mfderiv I I z p v : X) : X) = v := by
    subst h
    have hc := mfderiv_comp p (z.symm.mdifferentiable (by simp) (z p))
      (z.mdifferentiable (by simp) p)
    rw [show z.symm ∘ z = id from funext z.symm_apply_apply,mfderiv_id] at hc
    exact (DFunLike.congr_fun hc v).symm
  exact key _ x (z.apply_symm_apply x) _

omit hg [IsManifold I ∞ M] in
/-- The value of a covector on a coordinate vector. -/
theorem coords_sum (q : Covector M) (x v : X) :
    (coords z q x).ofLp ⬝ᵥ v.ofLp = q (z.symm x) (mfderiv I I z.symm x v) := by
  have h : v = ∑ a, v a • (axis a : X) := by
    ext i
    simp [axis,Finset.sum_apply,Pi.single_apply]
  let D : X →L[ℝ] TangentSpace I (z.symm x) := mfderiv I I z.symm x
  let L : X →L[ℝ] ℝ := (q (z.symm x)).comp D
  change _ = L v
  conv_rhs => rw [h,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

theorem matrix_pos (x : X) : (matrix (metric g z) x).PosDef := by
  have h := (Harmonic.coordinate_metric hg (globalChart_atlas z)).pos x (mem_univ x)
  rwa [← Harmonic.gram_metricMatrix] at h

/-- The raised covector in the chart. -/
theorem push_sharp (q : Covector M) (x : X) :
    (push z (sharp g q) x).ofLp = (matrix (metric g z) x)⁻¹ *ᵥ (coords z q x).ofLp := by
  have h : matrix (metric g z) x *ᵥ (push z (sharp g q) x).ofLp = (coords z q x).ofLp := by
    funext i
    have h₁ := form_matrix (metric g z) x (axis i) (push z (sharp g q) x)
    rw [show (axis i : X).ofLp = Pi.single i 1 from rfl,single_one_dotProduct] at h₁
    refine h₁.trans (((GlobalChart.riemannian z hg).symm _ _ _).trans ?_)
    have h₂ : metric g z x (push z (sharp g q) x) (axis i) =
        g (z.symm x) (mfderiv I I z.symm x (push z (sharp g q) x))
          (mfderiv I I z.symm x (axis i)) := rfl
    rw [h₂,show mfderiv I I z.symm x (push z (sharp g q) x) = sharp g q (z.symm x) from
      symm_push z _ x,Green.lower_sharp hg]
    rfl
  rw [← h,Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (matrix_pos z hg x).det_pos.ne'),
    Matrix.one_mulVec]

/-- The pairing of covectors in the chart. -/
theorem pair_coords (q b : Covector M) (x : X) : Green.pair g q b (z.symm x) =
    (coords z q x).ofLp ⬝ᵥ (matrix (metric g z) x)⁻¹ *ᵥ (coords z b x).ofLp := by
  rw [← push_sharp z hg b x,coords_sum]
  exact congrArg (q (z.symm x)) (symm_push z (sharp g b) x).symm

omit hg in
theorem pair_abs_le (hg : IsRiemannian I g) (q b : Covector M) (x : M) :
    |Green.pair g q b x| ≤ covectorLength g q x * covectorLength g b x := by
  have hs (v : TangentSpace I x) : 0 ≤ g x v v := by
    by_cases hv : v = 0
    · rw [hv,map_zero]
    · exact (hg.positive x v hv).le
  have h := LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le (g x).toBilinForm hs
    (sharp g q x) (sharp g b x)
  rw [Green.pair_eq hg,Green.covectorLength_eq hg,Green.covectorLength_eq hg,
    ← Real.sqrt_mul (hs _)]
  refine Real.abs_le_sqrt ?_
  rw [sq]
  refine le_trans (le_of_eq ?_) h
  exact congrArg (g x (sharp g q x) (sharp g b x) * ·) (hg.symm x _ _)

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- Measurability on the leaf is measurability in the chart. -/
theorem measurable_iff {G : Type*} [NormedAddCommGroup G] (hΛ : 1 ≤ Λ)
    (h : Comparable (metric g z) Λ) {f : M → G} :
    AEStronglyMeasurable f (volumeMeasure hg) ↔ AEStronglyMeasurable (f ∘ z.symm) volume := by
  have hs := (GlobalChart.riemannian z hg).symm
  have hm : MeasurableEmbedding z := z.toHomeomorph.measurableEmbedding
  have he : (f ∘ z.symm) ∘ z = f := funext fun x => congrArg f (z.symm_apply_apply x)
  have hk := hm.aestronglyMeasurable_map_iff (g := f ∘ z.symm) (μ := volumeMeasure hg)
  rw [he,show (volumeMeasure hg).map z = _ from GlobalChart.volume_map z hg] at hk
  exact hk.symm.trans ⟨fun hF => hF.mono_ac (Measure.absolutelyContinuous_of_le_smul
      (CoordinateDensity.volume_le hs hΛ h)),fun hF => hF.mono_ac
      (Measure.absolutelyContinuous_of_le_smul (CoordinateDensity.measure_le hs hΛ h))⟩

theorem ae_iff (hΛ : 1 ≤ Λ) (h : Comparable (metric g z) Λ) {P : M → Prop} :
    (∀ᵐ x ∂volumeMeasure hg, P x) ↔ ∀ᵐ x : X, P (z.symm x) := GlobalChart.ae_iff z hg hΛ h

omit hg [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
private theorem factor_le (hΛ : 1 ≤ Λ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    Λ ^ (((3:ℕ):ℝ) / (2 * p.toReal)) ≤ Λ ^ (3/2 : ℝ) := by
  refine Real.rpow_le_rpow_of_exponent_le hΛ ?_
  rcases eq_or_ne p ⊤ with rfl | ht
  · norm_num
  have h : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono ht hp
  rw [Nat.cast_ofNat,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The scalar norms on the leaf and in the chart are comparable. -/
theorem scalar_norms {G : Type*} [NormedAddCommGroup G] (hΛ : 1 ≤ Λ)
    (h : Comparable (metric g z) Λ) (f : M → G) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (f ∘ z.symm) p volume ≤ ENNReal.ofReal (Λ^(3/2:ℝ)) * eLpNorm f p (volumeMeasure hg) ∧
    eLpNorm f p (volumeMeasure hg) ≤
      ENNReal.ofReal (Λ^(3/2:ℝ)) * eLpNorm (f ∘ z.symm) p volume := by
  have hb := ENNReal.ofReal_le_ofReal (factor_le hΛ hp)
  exact ⟨(CoordinateDensity.eLpNorm_comp_le hg z.symm b₃ hΛ h f p).trans (mul_le_mul_left hb _),
    (CoordinateDensity.eLpNorm_le hg z.symm b₃ hΛ h f p).trans (mul_le_mul_left hb _)⟩

/-- The norms of a covector field and of its components are comparable. -/
theorem coords_norms (hΛ : 1 ≤ Λ) (h : Comparable (metric g z) Λ) (q : Covector M) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm (coords z q) p volume ≤
      ENNReal.ofReal (Λ^2) * eLpNorm (covectorLength g q) p (volumeMeasure hg) ∧
    eLpNorm (covectorLength g q) p (volumeMeasure hg) ≤
      ENNReal.ofReal (Λ^2) * eLpNorm (coords z q) p volume := by
  have hl := zero_lt_one.trans_le hΛ
  have hs := scalar_norms z hg hΛ h (covectorLength g q) hp
  have he : √Λ * Λ^(3/2:ℝ) = Λ^2 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hl,← Real.rpow_natCast]
    norm_num
  have hc (x : X) : 0 ≤ covectorLength g q (z.symm x) := Real.sqrt_nonneg _
  have h₁ : eLpNorm (coords z q) p volume ≤
      ENNReal.ofReal (√Λ) * eLpNorm (covectorLength g q ∘ z.symm) p volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => by
      rw [Function.comp_apply,Real.norm_of_nonneg (hc x)]
      exact (coords_bounds z hg hΛ h q x).1) p
  have h₂ : eLpNorm (covectorLength g q ∘ z.symm) p volume ≤
      ENNReal.ofReal (√Λ) * eLpNorm (coords z q) p volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => by
      rw [Function.comp_apply,Real.norm_of_nonneg (hc x)]
      exact (coords_bounds z hg hΛ h q x).2) p
  rw [← he,ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  constructor
  · refine h₁.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_right hs.1 _
  · refine hs.2.trans ?_
    rw [mul_comm (ENNReal.ofReal √Λ),mul_assoc]
    exact mul_le_mul_right h₂ _

variable {u : M → ℝ} {q b : Covector M}

omit hg in
/-- The components of a weak differential are the weak partial derivatives. -/
theorem coords_weak {hg : IsRiemannian I g} (h : WeakDifferential hg univ u q) :
    HasWeakGradient ⊤ (u ∘ z.symm) (coords z q) :=
  h.gradient (globalChart_atlas z) (subset_univ _)

omit hg in
theorem coords_measurable {hg : IsRiemannian I g} {p : ℝ≥0∞} (h : CovectorLocalLp hg univ p q) :
    AEStronglyMeasurable (coords z q) volume := by
  have hc : AEStronglyMeasurable (fun x => (coords z q x).ofLp) volume := by
    refine (aemeasurable_pi_lambda _ fun i => ?_).aestronglyMeasurable
    have hm := h.measurable _ (globalChart_atlas z) (subset_univ _) i
    rw [show (globalChart z).target = univ from rfl,Measure.restrict_univ] at hm
    exact hm.aemeasurable
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_aestronglyMeasurable hc

theorem coords_mem (hΛ : 1 ≤ Λ) (h : Comparable (metric g z) Λ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hq : AEStronglyMeasurable (coords z q) volume)
    (hm : MemLp (covectorLength g q) p (volumeMeasure hg)) : MemLp (coords z q) p volume :=
  ⟨hq,(coords_norms z hg hΛ h q hp).1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2)⟩

theorem pair_measurable (hΛ : 1 ≤ Λ) (h : Comparable (metric g z) Λ)
    (hq : AEStronglyMeasurable (coords z q) volume)
    (hb : AEStronglyMeasurable (coords z b) volume) :
    AEStronglyMeasurable (Green.pair g q b) (volumeMeasure hg) := by
  rw [measurable_iff z hg hΛ h]
  have he : Green.pair g q b ∘ z.symm = fun x => ∑ i, ∑ j,
      coords z q x i * ((matrix (metric g z) x)⁻¹ i j * coords z b x j) := by
    funext x
    rw [Function.comp_apply,pair_coords z hg]
    simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  have hc {f : X → X} (hf : AEStronglyMeasurable f volume) (i : Fin 3) :
      AEStronglyMeasurable (fun x => f x i) volume :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hf
  rw [he]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _
    fun j _ => (hc hq i).mul (((MetricWeights.inverse_continuous (GlobalChart.riemannian z hg)
      i j).aestronglyMeasurable).mul (hc hb j))

theorem length_measurable (hΛ : 1 ≤ Λ) (h : Comparable (metric g z) Λ)
    (hq : AEStronglyMeasurable (coords z q) volume) :
    AEStronglyMeasurable (covectorLength g q) (volumeMeasure hg) :=
  Real.continuous_sqrt.comp_aestronglyMeasurable (pair_measurable z hg hΛ h hq hq)

end Curvature.LeafInverse
