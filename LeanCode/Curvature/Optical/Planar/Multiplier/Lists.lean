import Curvature.Optical.Planar.Multiplier.Tests
import Curvature.Sharp.PlaneAction

/-!
# Multiplication on Sobolev lists

The argument for `st:fm096-2:leaf-multiplier` applies the same
compact-test estimate to all coordinates in an orthonormal basis.
The square-sum identity keeps the bound independent of the number
of coordinates. Equality of distributions on the compact core
identifies the extension on every Sobolev input.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions SchwartzMap
noncomputable section

namespace Curvature.Optical.Planar.Multiplier

open Sharp (X coord coordinateH coordinateH_sq coordinateH_schwartz)
open Sobolev (Hs)
open Sobolev.VectorDistribution (Test schwartz complexInjection evaluate)
open Initial.PlanarMultipliers (Action)
open Initial.ForcedStrip.Norms (testProduct)

variable {m : X → ℝ} {a L : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

abbrev Core (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  𝓓((⊤ : Opens X),E)

def coreSchwartz : Core E →ₗ[ℂ] 𝓢(X,E) where
  toFun φ := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  map_add' φ ψ := by ext; rfl
  map_smul' c φ := by ext; rfl

def readTest (a : ℝ) : Core E →ₗ[ℂ] Hs a 2 E :=
  (Hs.ofSchwartz a).toLinearMap.comp coreSchwartz

def multiplyTest (hm : ContDiff ℝ ∞ m) : Core E →ₗ[ℂ] Core E where
  toFun φ := ⟨fun x => coeff m x • φ x,(smooth hm).smul φ.contDiff,
    φ.hasCompactSupport.smul_left,subset_univ _⟩
  map_add' φ ψ := by
    ext x
    exact smul_add (coeff m x) (φ x) (ψ x)
  map_smul' c φ := by
    ext x
    exact smul_comm (coeff m x) c (φ x)

omit [FiniteDimensional ℂ E] in
theorem multiplyTest_apply (hm : ContDiff ℝ ∞ m) (φ : Core E) (x : X) :
    multiplyTest hm φ x = coeff m x • φ x := rfl

local instance : CompleteSpace E := FiniteDimensional.complete ℂ E

theorem read_dense (a : ℝ) : DenseRange (readTest (E := E) a) := by
  refine (Hs.dense_compact_physical a 2).mono ?_
  rintro _ ⟨φ,hφ,rfl⟩
  let ψ : Core E := ⟨φ,φ.smooth ⊤,hφ,subset_univ _⟩
  have he : coreSchwartz ψ = φ := by ext; rfl
  exact ⟨ψ,congrArg (Hs.ofSchwartz a) he⟩

theorem component_test {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) (i : ι)
    (a : ℝ) (φ : Core E) :
    coordinateH b i a (readTest a φ) =
      Hs.ofSchwartz a (schwartz (TestFunction.postcompCLM (coord b i) φ)) := by
  rw [readTest,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,coordinateH_schwartz]
  exact congrArg (Hs.ofSchwartz a) (by ext; rfl)

omit [FiniteDimensional ℂ E] in
theorem component_product {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) (i : ι)
    (hm : ContDiff ℝ ∞ m) (φ : Core E) :
    TestFunction.postcompCLM (coord b i) (multiplyTest hm φ) =
      testProduct (coeff m) (smooth hm) (TestFunction.postcompCLM (coord b i) φ) := by
  ext x
  exact (coord b i).map_smul (coeff m x) (φ x)

theorem list_test_bound (hm : ContDiff ℝ ∞ m) (A : Action (coeff m) a L) (φ : Core E) :
    ‖readTest a (multiplyTest hm φ)‖ ≤ L * ‖readTest a φ‖ := by
  have hL := (norm_nonneg _).trans A.bound
  let b := stdOrthonormalBasis ℂ E
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL (norm_nonneg _))).mp
  rw [ENNReal.ofReal_mul hL,ofReal_norm,ofReal_norm]
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp
  rw [ENNReal.rpow_two,ENNReal.rpow_two,coordinateH_sq b,mul_pow,coordinateH_sq b,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow,component_test,component_test,component_product]
  apply pow_le_pow_left' _ 2
  rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul hL]
  exact ENNReal.ofReal_le_ofReal (test_bound hm A _)

structure ComplexAction (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {m : X → ℝ} (hm : ContDiff ℝ ∞ m) (a L : ℝ) where
  op : Hs a 2 E →L[ℂ] Hs a 2 E
  bound : ‖op‖ ≤ L
  core : ∀ φ : Core E, op (readTest a φ) = readTest a (multiplyTest hm φ)

theorem lists (hm : ContDiff ℝ ∞ m) (A : Action (coeff m) a L) :
    Nonempty (ComplexAction E hm a L) := by
  let R := readTest (E := E) a
  let B := R.comp (multiplyTest hm)
  have he (φ : Core E) : ‖B φ‖ ≤ L * ‖R φ‖ := list_test_bound hm A φ
  have hd : DenseRange R := read_dense a
  exact ⟨B.extendOfNorm R,LinearMap.opNorm_extendOfNorm_le hd
    ((norm_nonneg _).trans A.bound) he,LinearMap.extendOfNorm_eq hd ⟨L,he⟩⟩

namespace ComplexAction

variable {hm : ContDiff ℝ ∞ m} (A : ComplexAction E hm a L)

theorem distribution (u : Hs a 2 E) (φ : Test 2 ℂ) :
    (complexInjection a (A.op u)).val φ =
      (complexInjection a u).val (testProduct (coeff m) (smooth hm) φ) := by
  let B := (evaluate (E := E) a φ).comp A.op
  let D := evaluate (E := E) a (testProduct (coeff m) (smooth hm) φ)
  have he : ⇑B = D := by
    refine (read_dense a).equalizer B.continuous D.continuous ?_
    funext ψ
    change Hs.action a (A.op (readTest a ψ)) (schwartz φ) =
      Hs.action a (readTest a ψ) (schwartz (testProduct (coeff m) (smooth hm) φ))
    rw [A.core]
    change Hs.action a (Hs.ofSchwartz a _) _ = Hs.action a (Hs.ofSchwartz a _) _
    rw [Hs.action_ofSchwartz,Hs.action_ofSchwartz]
    apply integral_congr_ae
    filter_upwards with x
    change φ x • (coeff m x • ψ x) = (coeff m x * φ x) • ψ x
    rw [smul_smul,mul_comm]
  exact congrFun he u

end ComplexAction
end Curvature.Optical.Planar.Multiplier
