import Curvature.Geometry.Current.Invariant
import Curvature.Green.Energy.Basic

/-!
# The product metric on the covariant derivative

For `st:green:truncation-bounds`, compute the derivative length in any
orthonormal tangent basis. The square of a section length is a smooth
scalar test. Metric compatibility controls each component of its
differential without any assumption that the section is nonzero.
-/

open Filter MeasureTheory Set Bundle FiberBundle Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Green
open Hilbert Hilbert.ManifoldEnergy
open Harmonic (X volumeMeasure)

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {V : M → Type*} [TopologicalSpace (TotalSpace B V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle B V] [VectorBundle ℝ B V]
    {D : CovariantDerivative I B V} {Z : ∀ x, V x}
local notation "T" => (fun x : M => TangentSpace I x)

def sectionSquare {M : Type*} {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℝ (V x)] (Z : ∀ x, V x) (q : M) : ℝ := ⟪Z q,Z q⟫

variable [SecondCountableTopology M]

def tangentBasis (hg : IsRiemannian I g) (x : M) :
    letI : RiemannianBundle T := hg.tangentMetric
    OrthonormalBasis (Fin 3) ℝ (TangentSpace I x) :=
  letI : RiemannianBundle T := hg.tangentMetric
  (EuclideanSpace.basisFun (Fin 3) ℝ).map ((frame hg).iso x).symm

def derivativeLength (hg : IsRiemannian I g) (D : CovariantDerivative I B V)
    (Z : ∀ x, V x) (x : M) : ℝ :=
  letI : RiemannianBundle T := hg.tangentMetric
  Current.mapLength (tangentBasis hg x) (D Z x).toLinearMap

omit [VectorBundle ℝ B V] in
theorem derivativeLength_eq (hg : IsRiemannian I g) (D : CovariantDerivative I B V)
    (Z : ∀ x, V x) (x : M) {ι : Type*} [Fintype ι] [DecidableEq ι] :
    letI : RiemannianBundle T := hg.tangentMetric
    ∀ b : OrthonormalBasis ι ℝ (TangentSpace I x),
      derivativeLength hg D Z x = Current.mapLength b (D Z x).toLinearMap := by
  letI : RiemannianBundle T := hg.tangentMetric
  intro b
  exact Current.mapLength_invariant (tangentBasis hg x) b _

omit [VectorBundle ℝ B V] in
theorem square_bound (hg : IsRiemannian I g)
    (hm : ∀ x : M, ∀ v : TangentSpace I x,
      mvfderiv I (sectionSquare Z) x v = 2 * ⟪D Z x v,Z x⟫) (x : M) :
    ‖d hg (frame hg) (sectionSquare Z) x‖ ^ 2 ≤
      4 * ‖Z x‖ ^ 2 * derivativeLength hg D Z x ^ 2 := by
  letI : RiemannianBundle T := hg.tangentMetric
  let b := tangentBasis hg x
  let q := sectionSquare Z
  let L := (D Z x).toLinearMap
  have he (v : TangentSpace I x) :
      ⟪gradient I g q x,v⟫ = 2 * ⟪L v,Z x⟫ := by
    have hh : ⟪gradient I g q x,v⟫ = g x (gradient I g q x) v :=
      congrArg (fun k : BilinearField I M => k x (gradient I g q x) v) hg.bundleMetric_inner
    exact hh.trans ((hg.gradient_pairing q x v).trans (hm x v))
  change ‖(frame hg).iso x (gradient I g q x)‖ ^ 2 ≤ 4 * ‖Z x‖ ^ 2 * Current.mapLength b L ^ 2
  rw [LinearIsometryEquiv.norm_map,← b.sum_sq_norm_inner_left,Current.mapLength,
    Current.length_sq,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [he,Real.norm_eq_abs,sq_abs]
  have hb := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (L (b i)) (Z x)) 2
  rw [sq_abs] at hb
  calc
    _ = 4 * ⟪L (b i),Z x⟫ ^ 2 := by ring
    _ ≤ 4 * (‖L (b i)‖ * ‖Z x‖) ^ 2 := by gcongr
    _ = _ := by ring

variable [ContMDiffVectorBundle ∞ B V I] [IsContMDiffRiemannianBundle I ∞ B V]

omit [IsManifold I ∞ M] [SecondCountableTopology M] [ContMDiffVectorBundle ∞ B V I] in
theorem sectionSquare_smooth (hZ : ContMDiff I (ModelWithCorners.prod I 𝓘(ℝ,B)) ∞ (T% Z)) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (sectionSquare Z) :=
  ContMDiff.inner_bundle (b := id) (v := Z) (w := Z) hZ hZ

omit [IsManifold I ∞ M] [SecondCountableTopology M] in
theorem sectionSquare_deriv [FiniteDimensional ℝ B] (hm : D.IsMetricCompatible)
    (hZ : ContMDiff I (ModelWithCorners.prod I 𝓘(ℝ,B)) ∞ (T% Z))
    (x : M) (v : TangentSpace I x) :
    mvfderiv I (sectionSquare Z) x v = 2 * ⟪D Z x v,Z x⟫ := by
  have hh := hZ.mdifferentiable (by simp) x
  let Y : ∀ y : M, TangentSpace I y := fun _ => v
  have he := hm.mvfderiv_inner_eq Y hh hh
  change mvfderiv I (sectionSquare Z) x v = ⟪D Z x v,Z x⟫ + ⟪Z x,D Z x v⟫ at he
  rw [he,real_inner_comm (Z x),two_mul]

end Curvature.Green
