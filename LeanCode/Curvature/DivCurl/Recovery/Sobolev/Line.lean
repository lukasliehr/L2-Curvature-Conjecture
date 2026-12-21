import Curvature.Sequence.GlobalSobolev
import Curvature.DivCurl.Notation.Geometry

/-!
# Scalar sections on a controlled cover

For `st:a21-intrinsic-recovery:bounds`, apply the bundle inequalities
to real-valued functions. The flat line connection has derivative length
equal to the metric operator norm of the scalar differential.
-/

open Filter MeasureTheory Set Bundle FiberBundle Manifold IsManifold
open scoped ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.DivCurl.Recovery.Line
open Harmonic (X)

local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {f : M → ℝ}
local notation "L" => Bundle.Trivial M ℝ

omit [IsManifold I ∞ M] in
private theorem regular {x : M} {σ : ∀ q, L q}
    (h : MDifferentiableAt I ((I).prod R) (T% σ) x) :
    MDifferentiableAt I R (fun y => σ y) x := by
  rw [mdifferentiableAt_section] at h
  exact h

def connection : CovariantDerivative I ℝ L where
  toFun σ := mvfderiv I (fun x => σ x)
  isCovariantDerivativeOnUniv := by
    constructor
    · intro σ τ x hσ hτ _
      exact mvfderiv_add (regular hσ) (regular hτ)
    · intro σ a x hσ ha _
      exact mvfderiv_smul ha (regular hσ)

theorem compatible : (connection (M := M)).IsMetricCompatible := by
  apply (CovariantDerivative.isMetricCompatible_iff _).mpr
  intro x Y σ τ _ hσ hτ
  have he := DFunLike.congr_fun (mvfderiv_mul (regular hσ) (regular hτ)) (Y x)
  change mvfderiv I (fun q => inner ℝ (σ q : ℝ) (τ q)) x (Y x) =
    inner ℝ (mvfderiv I (fun q => σ q) x (Y x)) (τ x) +
    inner ℝ (σ x : ℝ) (mvfderiv I (fun q => τ q) x (Y x))
  simp only [Real.inner_apply]
  refine he.trans ?_
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

theorem smooth : Current.SmoothConnection (connection (M := M)) := by
  intro U ho
  constructor
  intro σ hσ x hx
  have h : ContMDiffAt I R (∞ + 1) (fun q => σ q) x := by
    have hh := hσ.contMDiffAt (ho.mem_nhds hx)
    rw [contMDiffAt_section] at hh
    exact hh
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, (h.mfderiv_const (m := ∞) le_rfl).congr_of_eventuallyEq ?_⟩
  refine Eventually.of_forall fun y => ?_
  ext v
  simp [inTangentCoordinates,ContinuousLinearMap.inCoordinates]
  rfl

omit [IsManifold I ∞ M] in
theorem section_regular (hf : ContMDiff I R 1 f) :
    ContMDiff I ((I).prod R) 1 (fun x => TotalSpace.mk' ℝ (E := L) x (f x)) := by
  intro x
  rw [contMDiffAt_section]
  exact hf x

variable [SecondCountableTopology M] (hg : IsRiemannian I g)

theorem length (f : M → ℝ) (x : M) :
    Green.derivativeLength hg connection (fun q => f q) x = hg.differentialNorm f x := by
  letI : RiemannianBundle (fun q : M => TangentSpace I q) := hg.tangentMetric
  let b := Green.tangentBasis hg x
  have hb : ∀ i j, g x (b i) (b j) = if i = j then 1 else 0 := by
    intro i j
    exact (congrArg (fun G : BilinearField I M => G x (b i) (b j))
      hg.bundleMetric_inner.symm).trans (b.inner_eq_ite i j)
  let B : Frame hg x := ⟨b.toBasis,hb⟩
  have hn : 0 ≤ Green.derivativeLength hg connection (fun q => f q) x := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ hn (hg.differentialNorm_nonneg f x)).mp
  rw [Green.derivativeLength,Current.mapLength,Current.length_sq,differentialNorm_sq hg f B]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖mvfderiv I f x (b i)‖ ^ 2 = mvfderiv I f x (b i) ^ 2
  rw [Real.norm_eq_abs,sq_abs]

end Curvature.DivCurl.Recovery.Line
