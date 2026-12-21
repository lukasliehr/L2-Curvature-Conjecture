import Curvature.Optical.RegularizedLength.Scalar
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth regularized lengths of metric sections

Lemma `st:fm156-1:regularized-length`. The real bundle statement
requires the pairing derivative just for the section at hand.
A Hermitian section is treated on the underlying real bundle.
We sum the squares for any finite list of tangent vectors, hence
in particular for each orthonormal tangent basis. The last theorem
specializes to the componentwise derivative in a constant bundle.
-/

open Filter Module Set Manifold Bundle FiberBundle
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Optical.RegularizedLength

open DivCurl.Recovery.Kato (regularize)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {a : ℝ} {V : M → Type*}
    [∀ x, NormedAddCommGroup (V x)]

def value (U : ∀ x, V x) (a : ℝ) : M → ℝ := regularize (fun x => ‖U x‖) a

structure Estimate (I : ModelWithCorners ℝ E H) (U : ∀ x, V x)
    (D : ∀ p : M, TangentSpace I p → V p) (a : ℝ) : Prop where
  smooth : ContMDiff I 𝓘(ℝ,ℝ) ∞ (value U a)
  range : ∀ p, value U a p ∈ Icc 0 ‖U p‖
  direction : ∀ p, ∀ v : TangentSpace I p, |mvfderiv I (value U a) p v| ≤ ‖D p v‖
  length : ∀ p, ∀ {ι : Type} [Fintype ι] (e : ι → TangentSpace I p),
    √(∑ i, mvfderiv I (value U a) p (e i) ^ 2) ≤ √(∑ i, ‖D p (e i)‖ ^ 2)
  limit : ∀ p, ∀ δ : ℕ → ℝ, (∀ j, 0 < δ j) → Antitone δ → Tendsto δ atTop (𝓝 0) →
    Monotone (fun j => value U (δ j) p) ∧ Tendsto (fun j => value U (δ j) p) atTop (𝓝 ‖U p‖)

variable {U : ∀ x, V x}

theorem estimate [∀ x, InnerProductSpace ℝ (V x)]
    (D : ∀ p : M, TangentSpace I p → V p)
    (hs : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x => ‖U x‖^2))
    (hm : ∀ p v, mvfderiv I (fun x => ‖U x‖^2) p v = 2 * inner ℝ (D p v) (U p))
    (ha : 0 < a) : Estimate I U D a := by
  have hh (p : M) (v : TangentSpace I p) : |mvfderiv I (value U a) p v| ≤ ‖D p v‖ := by
    have hr : 0 < √(‖U p‖^2+a^2) := by positivity
    rw [value,derivative hs ha p v (hm p v),abs_div,abs_of_pos hr,div_le_iff₀ hr]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))) (norm_nonneg _))
  refine ⟨smooth hs ha,fun p => DivCurl.Recovery.Kato.range ha (norm_nonneg _),hh,?_,
    fun p _ h h' h'' => converge (norm_nonneg (U p)) h h' h''⟩
  intro p ι _ e
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hh p (e i)) 2

section Bundle
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace (TotalSpace A V)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle A V] [VectorBundle ℝ A V] [IsContMDiffRiemannianBundle I ∞ A V]
    {D : CovariantDerivative I A V}
local notation "B" => I.prod 𝓘(ℝ,A)

theorem section_length (hu : ContMDiff I B ∞ (T% U))
    (hm : ∀ p v, mvfderiv I (fun x => ‖U x‖^2) p v = 2 * inner ℝ (D U p v) (U p))
    (ha : 0 < a) : Estimate I U (fun p v => D U p v) a := by
  apply estimate _ _ hm ha
  simpa only [real_inner_self_eq_norm_sq] using!
    (ContMDiff.inner_bundle (b := id) (v := U) (w := U) hu hu)

theorem metric [FiniteDimensional ℝ A] [ContMDiffVectorBundle ∞ A V I]
    (hu : ContMDiff I B ∞ (T% U)) (hm : D.IsMetricCompatible)
    (ha : 0 < a) : Estimate I U (fun p v => D U p v) a :=
  section_length hu (fun p => Lapse.length_derivative hm (hu.mdifferentiable (by simp) p)) ha

end Bundle

section Hermitian
attribute [local instance] InnerProductSpace.complexToReal
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace (TotalSpace A V)] [∀ x, InnerProductSpace ℂ (V x)]
    [FiberBundle A V] [VectorBundle ℝ A V] [IsContMDiffRiemannianBundle I ∞ A V]
    {D : CovariantDerivative I A V}

theorem hermitian (hu : ContMDiff I (I.prod 𝓘(ℝ,A)) ∞ (T% U))
    (hm : ∀ p v, mvfderiv I (fun x => ‖U x‖^2) p v =
      2 * (inner ℂ (D U p v) (U p)).re)
    (ha : 0 < a) : Estimate I U (fun p v => D U p v) a :=
  section_length (D := D) hu hm ha

end Hermitian

theorem trivial {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {u : M → A} (hu : ContMDiff I 𝓘(ℝ,A) ∞ u) (ha : 0 < a) :
    Estimate (V := fun _ => A) I u (fun p v => mvfderiv I u p v) a := by
  refine estimate _ (fun p => ContDiffAt.comp_contMDiffAt
    (contDiff_norm_sq ℝ).contDiffAt (hu p)) ?_ ha
  intro p v
  have h := mfderiv_comp p ((contDiff_norm_sq ℝ (n := ∞)).differentiable
    (by simp) (u p)).mdifferentiableAt (hu.mdifferentiable (by simp) p)
  rw [mfderiv_eq_fderiv,fderiv_norm_sq_apply] at h
  refine (DFunLike.congr_fun h v).trans ?_
  rw [real_inner_comm,two_smul,two_mul]
  rfl

end Curvature.Optical.RegularizedLength
