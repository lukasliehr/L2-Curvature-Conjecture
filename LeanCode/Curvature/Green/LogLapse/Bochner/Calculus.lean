import Curvature.Green.LogLapse.Bochner.Trace

/-!
# Scalar Laplacian identities for the logarithmic lapse

For `st:global-maximal:lapse-W2`, the trace product rule gives both
cutoff identities, the logarithmic equation and the Laplacian of
the positive regularization of the gradient length.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Green.LogLapse

open Harmonic (X laplacian)
open Bochner (dfTensor)
open Tensor

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
local notation "b₀" => Initial.basis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {a b w n : M → ℝ} {k : Field X M 0 2}

omit [IsManifold I ∞ M] in
theorem real_deriv {φ : ℝ → ℝ} {c : ℝ} (ha : ContMDiff I ℝ₀ ∞ a)
    (x : M) (hφ : HasDerivAt φ c (a x)) (v : TangentSpace I x) :
    mvfderiv I (φ ∘ a) x v = c * mvfderiv I a x v := by
  have he := mfderiv_comp x hφ.differentiableAt.mdifferentiableAt
    (ha.mdifferentiable (by simp) x)
  rw [mfderiv_eq_fderiv] at he
  refine (DFunLike.congr_fun he v).trans ?_
  change fderiv ℝ φ (a x) (mvfderiv I a x v) = _
  rw [fderiv_eq_deriv_mul,hφ.deriv]

theorem laplacian_chain (ha : ContMDiff I ℝ₀ ∞ a) (hb : ContMDiff I ℝ₀ ∞ b)
    (hw : ContMDiff I ℝ₀ ∞ w)
    (he : ∀ x v, mvfderiv I a x v = b x * mvfderiv I w x v) (x : M) :
    laplacian hg a x = mvfderiv I b x (gradient I g w x) + b x * laplacian hg w x := by
  obtain ⟨e⟩ := DivCurl.frame_nonempty hg (by simp [X]) x
  have hd : dfTensor b₀ hg.toSmoothMetric a = b • dfTensor b₀ hg.toSmoothMetric w := by
    funext y
    apply (oneFormEquiv _).injective
    ext v
    rw [Pi.smul_apply',map_smul,LinearMap.smul_apply,smul_eq_mul,
      Bochner.df_apply _ ha,Bochner.df_apply _ hw]
    exact he y v
  rw [← traceAt_df hg ha e,hd,traceAt_smul_df hg hb hw e]

theorem laplacian_mul (ha : ContMDiff I ℝ₀ ∞ a) (hb : ContMDiff I ℝ₀ ∞ b) (x : M) :
    laplacian hg (a*b) x = a x * laplacian hg b x + b x * laplacian hg a x +
      2 * mvfderiv I a x (gradient I g b x) := by
  obtain ⟨e⟩ := DivCurl.frame_nonempty hg (by simp [X]) x
  have hd : dfTensor b₀ hg.toSmoothMetric (a*b) =
      a • dfTensor b₀ hg.toSmoothMetric b + b • dfTensor b₀ hg.toSmoothMetric a := by
    funext y
    apply (oneFormEquiv _).injective
    ext v
    rw [Pi.add_apply,Pi.smul_apply',Pi.smul_apply',map_add,map_smul,map_smul,
      LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,
      smul_eq_mul,Bochner.df_apply _ (ha.mul hb),Bochner.df_apply _ ha,Bochner.df_apply _ hb,
      mvfderiv_mul (ha.mdifferentiable (by simp) y) (hb.mdifferentiable (by simp) y)]
    simp
  have hs : mvfderiv I b x (gradient I g a x) = mvfderiv I a x (gradient I g b x) := by
    rw [← hg.gradient_pairing,← hg.gradient_pairing,hg.symm]
  rw [← traceAt_df hg (ha.mul hb) e,hd,
    traceAt_add hg (regular_smul_df hg ha hb) (regular_smul_df hg hb ha),
    traceAt_smul_df hg ha hb,traceAt_smul_df hg hb ha,hs]
  ring

theorem laplacian_fourth (hb : ContMDiff I ℝ₀ ∞ b) (x : M) :
    laplacian hg (fun x => b x ^ 4) x =
      4 * b x ^ 3 * laplacian hg b x + 12 * b x ^ 2 * hg.differentialNorm b x ^ 2 := by
  have h₄ (x : M) : HasDerivAt (fun t : ℝ => t^4) (4 * b x^3) (b x) := by
    simpa using! (hasDerivAt_id' (b x)).pow 4
  have h₃ : HasDerivAt (fun t : ℝ => 4*t^3) (12 * b x^2) (b x) := by
    convert! ((hasDerivAt_id' (b x)).pow 3).const_mul 4 using 1
    norm_num
    ring
  have hsm : ContMDiff I ℝ₀ ∞ (fun x => 4*b x^3) :=
    contMDiff_const.mul (hb.pow 3)
  have he := laplacian_chain hg (a := fun y => b y ^ 4) (hb.pow 4) hsm hb
    (fun y v => real_deriv hb y (h₄ y) v) x
  rw [he,show mvfderiv I (fun y => 4*b y^3) x (gradient I g b x) =
    12 * b x ^ 2 * mvfderiv I b x (gradient I g b x) from real_deriv hb x h₃ _,
    ← hg.gradient_pairing]
  have h := f_eq hg b x
  unfold f z at h
  rw [h]
  ring

omit [IsManifold I ∞ M] in
theorem smooth_log (hn : ContMDiff I ℝ₀ ∞ n) (hp : ∀ x, 0 < n x) :
    ContMDiff I ℝ₀ ∞ (Real.log ∘ n) :=
  fun x => (Real.contDiffAt_log.mpr (hp x).ne').comp_contMDiffAt (hn x)

theorem laplacian_log (hn : ContMDiff I ℝ₀ ∞ n) (hp : ∀ x, 0 < n x)
    (he : ∀ x, laplacian hg n x = V hg k x * n x) (x : M) :
    laplacian hg (Real.log ∘ n) x = V hg k x - f hg (Real.log ∘ n) x := by
  let w := Real.log ∘ n
  have hd (x) (v : TangentSpace I x) : mvfderiv I n x v = n x * mvfderiv I w x v := by
    rw [show mvfderiv I w x v = _ from real_deriv hn x (Real.hasDerivAt_log (hp x).ne') v,
      ← mul_assoc,mul_inv_cancel₀ (hp x).ne',one_mul]
  have h := laplacian_chain hg hn hn (smooth_log hn hp) hd x
  rw [he,hd,← hg.gradient_pairing] at h
  apply mul_left_cancel₀ (hp x).ne'
  change n x * laplacian hg w x = n x * (V hg k x - g x (gradient I g w x) (gradient I g w x))
  linarith only [h]

end Curvature.Green.LogLapse
