import Curvature.Geometry.OpenConnection
import Curvature.Tensor.Derivative.Charts

/-!
# Covariant differentiation of mixed tensor fields

Definition 10.22 (`st:geometry:tensor-derivative`). First specify the fibre
value on a direction in a preferred frame. The Jacobian calculation then
identifies this value in every chart. The derivative tensor has the new
direction in its first lower slot.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Tensor

open Atlas Chart

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {χ ξ : OpenPartialHomeomorph M E} {p : M}
    {g : BilinearField 𝓘(ℝ, E) M} [Fintype ι] [DecidableEq ι] {r s : ℕ}

local notation "I₀" => 𝓘(ℝ, E)

omit [IsManifold I₀ ∞ M] in
theorem covarAt_apply (b : Basis ι ℝ E) (g : BilinearField I₀ M)
    (χ : OpenPartialHomeomorph M E) (F : Field E M r s) (x v : E)
    (I : Fin r → ι) (J : Fin s → ι) :
    covarAt b g χ F x v I J =
      fderiv ℝ (inChart b χ F I J) x v +
      (∑ i, ∑ k, b.dualBasis (I i) (christoffel (coefficients χ g) x v (b k)) *
        inChart b χ F (Function.update I i k) J x) -
      ∑ j, ∑ k, b.dualBasis k (christoffel (coefficients χ g) x v (b (J j))) *
        inChart b χ F I (Function.update J j k) x := by
  simp only [covarAt, covar_apply, directional, gamma, chartArray, frameMatrix_apply,
    Matrix.of_apply]

/-- At fixed base point and fixed old indices the corrected component is
linear in the direction, even for the total chart representatives. -/
def directionForm (b : Basis ι ℝ E) (g : BilinearField I₀ M)
    (χ : OpenPartialHomeomorph M E) (F : Field E M r s) (x : E)
    (I : Fin r → ι) (J : Fin s → ι) : Dual ℝ E where
  toFun v := covarAt b g χ F x v I J
  map_add' u v := by
    simp only [covarAt_apply, map_add, add_apply, add_mul, Finset.sum_add_distrib]
    abel
  map_smul' t v := by
    simp only [covarAt_apply, map_smul, smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_sub, mul_add, Finset.mul_sum, mul_assoc]

def preferred (b : Basis ι ℝ E) (p : M) : Basis ι ℝ (TangentSpace I₀ p) :=
  coordinateBasis (chart_mem_maximalAtlas (I := I₀) p) (mem_chart_source E p) b

def modelDirection (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (p : M) :
    TangentSpace 𝓘(ℝ, E) p ≃L[ℝ] E :=
  differential (chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) p) (mem_chart_source E p)

def covAt (b : Basis ι ℝ E) (_hg : SmoothMetric I₀ g) (F : Field E M r s)
    (p : M) (v : TangentSpace I₀ p) : Tensor (TangentSpace I₀ p) r s :=
  (components (preferred b p) r s).symm fun ij =>
    covarAt b g (chartAt E p) F (chartAt E p p) (modelDirection E p v) ij.1 ij.2

def covAlong (b : Basis ι ℝ E) (hg : SmoothMetric I₀ g) (X : TangentField E M)
    (F : Field E M r s) : Field E M r s :=
  fun p => covAt b hg F p (X p)

def covariantDerivative (b : Basis ι ℝ E) (_hg : SmoothMetric I₀ g) (F : Field E M r s) :
    Field E M r (s + 1) := fun p =>
  (components (preferred b p) r (s + 1)).symm fun ij =>
    covarAt b g (chartAt E p) F (chartAt E p p) (b (ij.2 0)) ij.1 (Fin.tail ij.2)

theorem covariantDerivative_insert (b : Basis ι ℝ E) (hg : SmoothMetric I₀ g)
    (F : Field E M r s) (p : M) (v : TangentSpace I₀ p) :
    insert 0 v (covariantDerivative b hg F p) = covAt b hg F p v := by
  let L := modelDirection E p
  let B := preferred b p
  apply (components B r s).injective
  funext ij
  obtain ⟨I, J⟩ := ij
  rw [insert_first]
  simp only [covariantDerivative, covAt, B, LinearEquiv.apply_symm_apply, Fin.cons_zero,
    Fin.tail_cons]
  let l := directionForm b g (chartAt E p) F (chartAt E p p) I J
  have he (i : ι) : L (B i) = b i := L.apply_symm_apply (b i)
  have eq := congrArg (fun z => l (L z)) (B.sum_repr v)
  simp only [map_sum, map_smul, he, smul_eq_mul] at eq
  simpa only [Module.Basis.dualBasis_apply] using! eq

variable {U : Set M} {F : Field E M r s} {b : Basis ι ℝ E}

/-- The chosen representative has the corrected coordinate expression in
every chart, even when the open field domain is smaller than the chart. -/
theorem covAt_components (hg : SmoothMetric I₀ g) (hχ : χ ∈ maximalAtlas I₀ ∞ M)
    (hp : p ∈ χ.source) (hU : IsOpen U) (hu : p ∈ U) (hF : RegularOn b ∞ F U)
    (v : TangentSpace I₀ p) (I : Fin r → ι) (J : Fin s → ι) :
    components (coordinateBasis hχ hp b) r s (covAt b hg F p v) (I, J) =
      covarAt b g χ F (χ p) (differential hχ hp v) I J := by
  have ha := chart_mem_maximalAtlas (I := I₀) (n := ∞) p
  have hpa := mem_chart_source E p
  rw [components_transition (preferred b p), covarAt_change b hg ha hχ hU hF hpa hp hu v,
    act_apply, jacobian_eq b ha hχ hpa hp, jacobian_eq b hχ ha hp hpa]
  simp only [covAt, LinearEquiv.apply_symm_apply]
  rfl

theorem covAlong_inChart (hg : SmoothMetric I₀ g) (hχ : χ ∈ maximalAtlas I₀ ∞ M)
    (hp : p ∈ χ.source) (hU : IsOpen U) (hu : p ∈ U) (hF : RegularOn b ∞ F U)
    (X : TangentField E M) (I : Fin r → ι) (J : Fin s → ι) :
    inChart b χ (covAlong b hg X F) I J (χ p) =
      covarAt b g χ F (χ p) (vectorCoords χ X (χ p)) I J := by
  rw [inChart_apply b hχ hp, vectorCoords_apply hχ hp]
  exact covAt_components hg hχ hp hU hu hF _ I J

theorem covariantDerivative_inChart (hg : SmoothMetric I₀ g) (hχ : χ ∈ maximalAtlas I₀ ∞ M)
    (hp : p ∈ χ.source) (hU : IsOpen U) (hu : p ∈ U) (hF : RegularOn b ∞ F U)
    (I : Fin r → ι) (J : Fin (s + 1) → ι) :
    inChart b χ (covariantDerivative b hg F) I J (χ p) =
      covarAt b g χ F (χ p) (b (J 0)) I (Fin.tail J) := by
  let B := coordinateBasis hχ hp b
  rw [inChart_apply b hχ hp]
  have h := insert_basis B (covariantDerivative b hg F p) (J 0) I (Fin.tail J)
  rw [Fin.cons_self_tail, covariantDerivative_insert] at h
  have hj : differential hχ hp (B (J 0)) = b (J 0) :=
    (differential hχ hp).apply_symm_apply _
  exact h.symm.trans ((covAt_components hg hχ hp hU hu hF (B (J 0)) I (Fin.tail J)).trans
    (by rw [hj]))

end Curvature.Tensor
