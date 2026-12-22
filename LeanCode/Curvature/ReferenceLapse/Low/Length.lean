import Curvature.Elliptic.ReferenceLapse.TensorSix
import Curvature.Green.LogLapse.Bochner.Regularize
import Curvature.Green.Truncation

/-!
# Lengths with a smooth square

For `st:fd154-2:lapse-gradient` and `st:a20-reference-potential:supremum`. The length of a smooth
section of a metric bundle is not differentiable at its zeros, but its square `h²` is smooth and
`|d(h²)| ≤ 2h|DX|`. All the estimates of the two lemmas use a section only through this pair of
functions. The class of such pairs is stable under products with cutoffs and under orthogonal sums.
The regularization `√(h² + t²) - t` is smooth and its differential is bounded by the same length.
-/

open Filter MeasureTheory Set Manifold Bundle
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.ReferenceLapse
open Harmonic (X laplacian volumeMeasure)
open Green.LogLapse (f_eq real_deriv laplacian_chain)
open DivCurl.Recovery.Kato (regularize)
open Sobolev (S₃)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
local notation "b₀" => Initial.basis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {a b h d h' d' : M → ℝ} {t : ℝ} {x : M}

section Differential

theorem differential_apply_le (a : M → ℝ) (x : M) (v : TangentSpace I x) :
    letI : RiemannianBundle (fun q : M => TangentSpace I q) := hg.tangentMetric
    ‖mvfderiv I a x v‖ ≤ hg.differentialNorm a x * ‖v‖ := by
  letI : RiemannianBundle (fun q : M => TangentSpace I q) := hg.tangentMetric
  have hh := (mfderiv I 𝓘(ℝ) a x).le_opNorm v
  rw [norm_tangentSpace_vectorSpace] at hh
  exact hh

/-- The length of the differential of a product. -/
theorem differentialNorm_mul (ha : MDifferentiableAt I ℝ₀ a x) (hb : MDifferentiableAt I ℝ₀ b x) :
    hg.differentialNorm (a*b) x ≤
      |a x| * hg.differentialNorm b x + |b x| * hg.differentialNorm a x := by
  letI : RiemannianBundle (fun q : M => TangentSpace I q) := hg.tangentMetric
  have hn := hg.differentialNorm_nonneg a x
  have hm := hg.differentialNorm_nonneg b x
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [norm_tangentSpace_vectorSpace]
  change ‖mvfderiv I (a*b) x v‖ ≤ _
  rw [mvfderiv_mul ha hb,add_apply,smul_apply,smul_apply,add_mul,mul_assoc,mul_assoc]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (differential_apply_le hg b x v) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (differential_apply_le hg a x v) (abs_nonneg _))

/-- The length of the differential of a sum. -/
theorem differentialNorm_add (ha : MDifferentiableAt I ℝ₀ a x) (hb : MDifferentiableAt I ℝ₀ b x) :
    hg.differentialNorm (a+b) x ≤ hg.differentialNorm a x + hg.differentialNorm b x := by
  letI : RiemannianBundle (fun q : M => TangentSpace I q) := hg.tangentMetric
  have hn := hg.differentialNorm_nonneg a x
  have hm := hg.differentialNorm_nonneg b x
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [norm_tangentSpace_vectorSpace]
  change ‖mvfderiv I (a+b) x v‖ ≤ _
  rw [mvfderiv_add ha hb,add_apply,add_mul]
  exact (norm_add_le _ _).trans
    (add_le_add (differential_apply_le hg a x v) (differential_apply_le hg b x v))

/-- Proportional differentials have proportional lengths. -/
theorem differentialNorm_scale {c : ℝ} (h : ∀ v, mvfderiv I a x v = c * mvfderiv I b x v) :
    hg.differentialNorm a x = |c| * hg.differentialNorm b x := by
  obtain ⟨e⟩ := DivCurl.frame_nonempty hg (by simp [X]) x
  have hn := hg.differentialNorm_nonneg b x
  apply (sq_eq_sq₀ (hg.differentialNorm_nonneg a x) (by positivity)).mp
  rw [mul_pow,sq_abs,DivCurl.differentialNorm_sq hg a e,DivCurl.differentialNorm_sq hg b e,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_pow]
  exact congrArg (· ^ 2) (h (e.val i))

end Differential

/-- A nonnegative function h with a smooth square and a continuous bound d for its derivative, in
the form `|d(h²)| ≤ 2hd` which has a meaning at the zeros of h. -/
structure Length (h d : M → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ h x
  bound : ∀ x, 0 ≤ d x
  smooth : ContMDiff I ℝ₀ ∞ fun x => h x ^ 2
  continuous : Continuous d
  deriv : ∀ x, hg.differentialNorm (fun y => h y ^ 2) x ≤ 2 * h x * d x

namespace Length

omit [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M] in
theorem root_pos (h : M → ℝ) (ht : 0 < t) (x : M) : 0 < √(h x ^ 2 + t ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)

variable {hg} (H : Length hg h d) (H' : Length hg h' d')
include H

theorem continuous_left : Continuous h :=
  H.smooth.continuous.sqrt.congr fun x => Real.sqrt_sq (H.nonneg x)

section Regularize
variable (ht : 0 < t)
include ht

theorem smooth_regularize : ContMDiff I ℝ₀ ∞ (regularize h t) := by
  have hs : ContMDiff I ℝ₀ ∞ fun x => √(h x ^ 2 + t ^ 2) := fun x =>
    ContDiffAt.comp_contMDiffAt (f := fun q => h q ^ 2 + t ^ 2)
      (Real.contDiffAt_sqrt (by positivity)) ((H.smooth x).add contMDiffAt_const)
  exact hs.sub contMDiff_const

theorem square_deriv (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y => h y ^ 2) x v =
      2 * √(h x ^ 2 + t ^ 2) * mvfderiv I (regularize h t) x v := by
  have he : (fun y => h y ^ 2) = (fun s : ℝ => (s+t)^2 - t^2) ∘ regularize h t := by
    funext y
    rw [Function.comp_apply,regularize,sub_add_cancel,Real.sq_sqrt (by positivity)]
    ring
  have hd : HasDerivAt (fun s : ℝ => (s+t)^2 - t^2) (2 * √(h x ^ 2 + t ^ 2))
      (regularize h t x) := by
    have hd := (((hasDerivAt_id' (regularize h t x)).add_const t).pow 2).sub_const (t^2)
    have hr : regularize h t x + t = √(h x ^ 2 + t ^ 2) := sub_add_cancel _ _
    simp only [hr] at hd
    simpa using hd
  rw [he]
  exact real_deriv (H.smooth_regularize ht) x hd v

theorem regularize_deriv (x : M) : hg.differentialNorm (regularize h t) x ≤ d x := by
  have hw := root_pos h ht x
  have he := differentialNorm_scale hg (H.square_deriv ht x)
  rw [abs_of_pos (by positivity)] at he
  refine le_of_mul_le_mul_left ?_ (show 0 < 2 * √(h x ^ 2 + t ^ 2) by positivity)
  refine he.symm.le.trans ((H.deriv x).trans (mul_le_mul_of_nonneg_right ?_ (H.bound x)))
  exact mul_le_mul_of_nonneg_left
    (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))) (by norm_num)

/-- `v Δv = Δ(h²/2) - |dv|²` for `v = √(h² + t²)`. -/
theorem laplacian_regularize (x : M) :
    √(h x ^ 2 + t ^ 2) * laplacian hg (regularize h t) x =
      (1/2:ℝ) * laplacian hg (fun y => h y ^ 2) x -
        hg.differentialNorm (regularize h t) x ^ 2 := by
  have hs := H.smooth_regularize ht
  let c : M → ℝ := fun y => 2 * (regularize h t y + t)
  have hc : ContMDiff I ℝ₀ ∞ c := contMDiff_const.mul (hs.add contMDiff_const)
  have he (y : M) : c y = 2 * √(h y ^ 2 + t ^ 2) := by rw [← sub_add_cancel (√_) t]; rfl
  have h₁ := laplacian_chain hg H.smooth hc hs
    (fun y v => (H.square_deriv ht y v).trans (by rw [← he])) x
  have hd : HasDerivAt (fun s : ℝ => 2 * (s+t)) 2 (regularize h t x) := by
    simpa using ((hasDerivAt_id' (regularize h t x)).add_const t).const_mul 2
  have h₂ : mvfderiv I c x (gradient I g (regularize h t) x) =
      2 * mvfderiv I (regularize h t) x (gradient I g (regularize h t) x) := real_deriv hs x hd _
  rw [h₂,← hg.gradient_pairing,he] at h₁
  have h₃ := f_eq hg (regularize h t) x
  unfold Green.LogLapse.f Green.LogLapse.z at h₃
  linarith only [h₁,h₃]

end Regularize

/-- The product with a nonnegative smooth function. -/
theorem cut (ha : ContMDiff I ℝ₀ ∞ a) (h₀ : ∀ x, 0 ≤ a x) :
    Length hg (fun x => a x * h x) (fun x => hg.differentialNorm a x * h x + a x * d x) := by
  have he : (fun x => (a x * h x) ^ 2) = (a*a) * fun x => h x ^ 2 := by
    funext x
    simp only [Pi.mul_apply]
    ring
  refine ⟨fun x => mul_nonneg (h₀ x) (H.nonneg x),fun x => add_nonneg
    (mul_nonneg (hg.differentialNorm_nonneg a x) (H.nonneg x)) (mul_nonneg (h₀ x) (H.bound x)),
    he ▸ (ha.mul ha).mul H.smooth,((hg.continuous_differentialNorm (ha.of_le (by simp))).mul
      H.continuous_left).add (ha.continuous.mul H.continuous),fun x => ?_⟩
  rw [he]
  have ha' := ha.mdifferentiable (by simp) x
  have h₁ := differentialNorm_mul hg ha' ha'
  have h₂ := differentialNorm_mul hg ((ha.mul ha).mdifferentiable (by simp) x)
    (H.smooth.mdifferentiable (by simp) x)
  rw [Pi.mul_apply,abs_of_nonneg (mul_nonneg (h₀ x) (h₀ x)),abs_of_nonneg (sq_nonneg _)] at h₂
  rw [abs_of_nonneg (h₀ x)] at h₁
  refine h₂.trans ((add_le_add (mul_le_mul_of_nonneg_left (H.deriv x) (mul_nonneg (h₀ x) (h₀ x)))
    (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _))).trans_eq ?_)
  ring

include H' in
/-- The orthogonal sum. -/
theorem join : Length hg (fun x => √(h x ^ 2 + h' x ^ 2)) (fun x => √(d x ^ 2 + d' x ^ 2)) := by
  have he : (fun x => √(h x ^ 2 + h' x ^ 2) ^ 2) = (fun x => h x ^ 2) + fun x => h' x ^ 2 :=
    funext fun x => Real.sq_sqrt (by positivity)
  refine ⟨fun x => Real.sqrt_nonneg _,fun x => Real.sqrt_nonneg _,he ▸ H.smooth.add H'.smooth,
    ((H.continuous.pow 2).add (H'.continuous.pow 2)).sqrt,fun x => ?_⟩
  rw [he]
  refine (differentialNorm_add hg (H.smooth.mdifferentiable (by simp) x)
    (H'.smooth.mdifferentiable (by simp) x)).trans ((add_le_add (H.deriv x) (H'.deriv x)).trans ?_)
  have hc : h x * d x + h' x * d' x ≤ √(h x ^ 2 + h' x ^ 2) * √(d x ^ 2 + d' x ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith only [sq_nonneg (h x * d' x - h' x * d x)]
  linarith only [hc]

/-- The Sobolev bound in a comparable global chart. -/
theorem six [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (z : Diffeomorph I I M X ∞) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hz : CoordinateDensity.Comparable (CoordinateDensity.pullback g z.symm) Λ)
    (hF : eLpNorm h 2 (volumeMeasure hg) < ⊤ ∨ eLpNorm h 4 (volumeMeasure hg) < ⊤) :
    eLpNorm h 6 (volumeMeasure hg) ≤
      ENNReal.ofReal (S₃ * Λ ^ (3/2:ℝ)) * eLpNorm d 2 (volumeMeasure hg) :=
  Elliptic.ReferenceLapse.length_six hg z (EuclideanSpace.basisFun (Fin 3) ℝ) hΛ hz H.nonneg
    (fun _ ht => (H.smooth_regularize ht).of_le (by simp)) (fun _ ht x =>
      (Elliptic.ReferenceLapse.differentialLength_eq hg _ x).trans_le (H.regularize_deriv ht x)) hF

end Length

/-- The length of a smooth covariant tensor field with its Levi-Civita derivative. -/
theorem Length.tensor {q : ℕ} {F : Tensor.Field X M 0 q} (hF : Tensor.RegularOn b₀ ∞ F univ) :
    Length hg (fun x => hg.tensorNorm (F x))
      (fun x => hg.tensorNorm (Tensor.covariantDerivative b₀ hg.toSmoothMetric F x)) := by
  have hD := Tensor.smooth_covariantDerivative hg.toSmoothMetric isOpen_univ hF
  refine ⟨fun x => Real.sqrt_nonneg _,fun x => Real.sqrt_nonneg _,
    hg.smooth_tensor_square hF.coarea,?_,Green.LogLapse.length_deriv_le hg hF⟩
  exact (hg.smooth_tensor_square hD.coarea).continuous.sqrt.congr fun x =>
    Real.sqrt_sq (Real.sqrt_nonneg _)

/-- The length of a differential with the length of the Hessian. -/
theorem Length.gradient {n : M → ℝ} (hn : ContMDiff I ℝ₀ ∞ n) :
    Length hg (hg.differentialNorm n)
      (fun x => hg.tensorNorm (Tensor.hessian b₀ hg.toSmoothMetric n x)) := by
  have h := Length.tensor hg (Green.LogLapse.regular_df hg hn)
  rwa [show (fun x => hg.tensorNorm (Bochner.dfTensor b₀ hg.toSmoothMetric n x)) =
    hg.differentialNorm n from funext (Green.LogLapse.df_length hg hn)] at h

section Sections

variable [SecondCountableTopology M] {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] {V : M → Type*} [TopologicalSpace (TotalSpace A V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle A V]
    [VectorBundle ℝ A V] [ContMDiffVectorBundle ∞ A V I] [IsContMDiffRiemannianBundle I ∞ A V]
    {D : CovariantDerivative I A V} {F : ∀ x, V x}

/-- The length of a smooth section of a metric bundle with a smooth metric connection. -/
theorem Length.section (hD : Current.SmoothConnection D) (hm : D.IsMetricCompatible)
    (hF : ContMDiff I ((I).prod 𝓘(ℝ,A)) ∞ (T% F)) :
    Length hg (fun x => ‖F x‖) (fun x => Elliptic.ReferenceLapse.covectorLength hg (D F x)) := by
  have he : (fun x => ‖F x‖ ^ 2) = Green.sectionSquare F :=
    funext fun x => (real_inner_self_eq_norm_sq _).symm
  refine ⟨fun x => norm_nonneg _,fun x => Real.sqrt_nonneg _,
    he ▸ Green.sectionSquare_smooth hF,Green.derivativeLength_continuous hF hg hD,fun x => ?_⟩
  rw [he]
  obtain ⟨e⟩ := DivCurl.frame_nonempty hg (by simp [X]) x
  have hc : 0 ≤ Elliptic.ReferenceLapse.covectorLength hg (D F x) := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ 2 * ‖F x‖ * _)
  rw [DivCurl.differentialNorm_sq hg _ e,mul_pow,
    Elliptic.ReferenceLapse.covectorLength_frame hg e.property,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Green.sectionSquare_deriv hm hF x (e.val i)
  have hb := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (D F x (e.val i)) (F x)) 2
  rw [sq_abs] at hb
  change mvfderiv I (Green.sectionSquare F) x (e.val i) ^ 2 ≤ _
  rw [h]
  calc
    _ = 4 * inner ℝ (D F x (e.val i)) (F x) ^ 2 := by ring
    _ ≤ 4 * (‖D F x (e.val i)‖ * ‖F x‖) ^ 2 := by gcongr
    _ = _ := by ring

end Sections

end Curvature.ReferenceLapse
