import Curvature.Sequence.Bundle.Basic
import Curvature.Geometry.ConnectionCoordinates

/-!
# Components and the tangent frame

In `st:sequence:bundle-setting` evaluate a bundle-valued tensor
on the tangent vectors induced by a chart. The product of the
component functions of the inputs gives the coefficient of each
ordered tuple in a multilinear expansion.
-/

open Filter Module Set IsManifold Bundle FiberBundle
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Sequence.Bundle
open Atlas

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {χ : OpenPartialHomeomorph M E} {p : M} {g : BilinearField 𝓘(ℝ,E) M}

local notation "I" => 𝓘(ℝ,E)

omit [IsManifold I ∞ M] in
theorem constantField_eq (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (b : Basis ι ℝ E) (j : ι) :
    constantField χ (b j) p = coordinateBasis hχ hp b j := by
  rw [constantField,coordinateBasis_apply]
  exact DFunLike.congr_fun (ContinuousLinearMap.inverse_equiv (differential hχ hp)) (b j)

variable [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E]

theorem vectorDerivative_constantField (hg : SmoothMetric I g)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (b : Basis ι ℝ E) (i j : ι) :
    hg.vectorDerivative (constantField χ (b j)) p (constantField χ (b i) p) =
      ∑ a, b.dualBasis a (Chart.christoffel (coefficients χ g) (χ p) (b i) (b j)) •
        constantField χ (b a) p := by
  apply (differential hχ hp).injective
  change differential hχ hp (hg.cov (constantField χ (b i)) (constantField χ (b j)) p) = _
  rw [hg.cov_constant hχ hp,map_sum]
  simp only [map_smul,constantField_eq hχ hp,coordinateBasis_apply,
    ContinuousLinearEquiv.apply_symm_apply,Basis.dualBasis_apply]
  exact (b.sum_repr _).symm

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    {i : ℕ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem eval_expansion (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (b : Basis ι ℝ E) (U : Field E V i) (Y : Fin i → Vector E M) :
    eval U Y p = ∑ J : Fin i → ι,
      (∏ j, b.dualBasis (J j) (vectorCoords χ (Y j) (χ p))) •
        eval U (fun j => constantField χ (b (J j))) p := by
  let c (j : Fin i) (a : ι) := b.dualBasis a (vectorCoords χ (Y j) (χ p))
  let Z (j : Fin i) (a : ι) := c j a • constantField χ (b a) p
  have he (j) : Y j p = ∑ a, Z j a := by
    apply (differential hχ hp).injective
    simp only [map_sum,Z,c,map_smul,constantField_eq hχ hp,coordinateBasis_apply,
      ContinuousLinearEquiv.apply_symm_apply,Basis.dualBasis_apply,vectorCoords_apply hχ hp]
    exact (b.sum_repr _).symm
  unfold eval
  rw [show (fun j => Y j p) = (fun j => ∑ a, Z j a) from funext he,
    (U p).map_sum (α := fun _ => ι) Z]
  exact Finset.sum_congr rfl fun J _ =>
    (U p).map_smul_univ (fun j => c j (J j)) (fun j => constantField χ (b (J j)) p)

variable [TopologicalSpace (TotalSpace A V)] [FiberBundle A V] [VectorBundle ℝ A V]
    {k : ℕ∞ω} {O : Set M} {U : Field E V i}

theorem regular_iff_components (b : Basis ι ℝ E) (hk : k + 1 ≤ ∞) (ho : IsOpen O) :
    Regular A k O U ↔
      ∀ χ ∈ maximalAtlas I ∞ M, ∀ J : Fin i → ι,
        ContMDiffOn I ((I).prod 𝓘(ℝ,A)) k
          (T% (eval U (fun j => constantField χ (b (J j))))) (O ∩ χ.source) := by
  have hk' : k ≤ ∞ := le_trans le_self_add hk
  constructor
  · intro h χ hχ J
    exact h _ inter_subset_left (ho.inter χ.open_source) _
      (fun _ => ((constantField_smooth hχ _).of_le hk').mono inter_subset_right)
  intro h W hw hw' Y hY x hx
  let ξ := chartAt E x
  have hξ := chart_mem_maximalAtlas («I» := I) (n := ∞) x
  have h₀ := mem_chart_source E x
  let c (j : Fin i) (a : ι) (q : M) := b.dualBasis a (vectorCoords ξ (Y j) (ξ q))
  have hs (j a) : ContMDiffAt I 𝓘(ℝ,ℝ) k (c j a) x := by
    have hv := (vectorCoords_regularAt_iff hξ h₀ hk).mpr
      ((hY j).contMDiffAt (hw'.mem_nhds hx))
    exact (((b.dualBasis a).toContinuousLinearMap.contDiff.contDiffAt.comp _ hv).contMDiffAt).comp x
      ((contMDiffAt_of_mem_maximalAtlas hξ h₀).of_le hk')
  let Z (J : Fin i → ι) := eval U (fun j => constantField ξ (b (J j)))
  have ht (J) : ContMDiffAt I ((I).prod 𝓘(ℝ,A)) k (T% (Z J)) x :=
    (h ξ hξ J).contMDiffAt ((ho.inter ξ.open_source).mem_nhds ⟨hw hx,h₀⟩)
  let W' (J : Fin i → ι) (q : M) := (∏ j, c j (J j) q) • Z J q
  have hs' (J) : ContMDiffAt I ((I).prod 𝓘(ℝ,A)) k (T% (W' J)) x :=
    (ContMDiffAt.prod (f := fun j => c j (J j)) (t := Finset.univ)
      (fun j _ => hs j _)).smul_section (ht J)
  apply ContMDiffAt.contMDiffWithinAt
  apply (ContMDiffAt.sum_section (s := Finset.univ) (t := W')
    (fun J _ => hs' J)).congr_of_eventuallyEq
  filter_upwards [ξ.open_source.mem_nhds h₀] with q hq
  exact congrArg (TotalSpace.mk' A q) (eval_expansion hξ hq b U Y)

end Curvature.Sequence.Bundle
