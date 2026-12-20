import Curvature.DivCurl.Components.Fields
import Curvature.DivCurl.Components.Slice
import Curvature.Geometry.GeometricCurvature

/-!
# The derivative slots of the local second form

For `st:weighted-divcurl:components`, compare the actual tensor derivative
with the derivative in an adapted slice chart. A germ of the second form
suffices. The two Christoffel corrections apply to the two old slots and
the differentiation direction is prepended.
-/

noncomputable section

open Module Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace Curvature.DivCurl
open Chart Hypersurface Atlas

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Local

/-- The covariant derivative, bilinear in the remaining two slots. -/
def derivativeForm (s : Slice E F) (x u : E) : Chart.Form E :=
  let Γ := christoffel s.h x u
  fderiv ℝ s.b x u - (s.b x).comp Γ - (Γ.precomp ℝ).comp (s.b x)

theorem derivativeForm_apply (s : Slice E F) (x u v w : E) :
    derivativeForm s x u v w = s.db x u v w := rfl

private theorem expand_left (b : Basis ι ℝ E) (B : Chart.Form E) (u v : E) :
    ∑ i, b.dualBasis i u * B (b i) v = B u v := by
  conv_rhs => rw [← b.sum_repr u]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, Basis.dualBasis_apply]

private theorem expand_right (b : Basis ι ℝ E) (B : Chart.Form E) (u v : E) :
    ∑ i, b.dualBasis i v * B u (b i) = B u v := by
  conv_rhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, Basis.dualBasis_apply]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {χ : OpenPartialHomeomorph M E} {x : E} {p : M}
    {a k : BilinearField 𝓘(ℝ, E) M} {s : Slice E F}

local notation "I" => 𝓘(ℝ, E)

private theorem component_derivative (b : Basis ι ℝ E) (hχ : χ ∈ maximalAtlas I ∞ M)
    (ht : x ∈ χ.target) (hx : x ∈ s.U) (hm : s.h = coefficients χ a)
    (hb : s.b =ᶠ[𝓝 x] coefficients χ k)
    (v : E) (P : Fin 0 → ι) (Q : Fin 2 → ι) :
    Tensor.covarAt b a χ (Tensor.ofFormField k) x v P Q =
      s.db x v (b (Q 0)) (b (Q 1)) := by
  have he (A : Fin 2 → ι) :
      Tensor.inChart b χ (Tensor.ofFormField k) P A =ᶠ[𝓝 x]
        fun y ↦ s.b y (b (A 0)) (b (A 1)) := by
    filter_upwards [χ.open_target.mem_nhds ht, hb] with y hy hby
    rw [Tensor.inChart_ofFormField b hχ k P A hy, hby]
  have hd := ((s.smooth_b.contDiffAt
    (s.metric.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hD := (hasFDerivAt_eval (hasFDerivAt_eval hd (b (Q 0))) (b (Q 1))).fderiv
  rw [Tensor.covarAt_apply, (he Q).fderiv_eq (𝕜 := ℝ), hD, ← hm]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.sum_univ_two,
    (he _).eq_of_nhds, Function.update_self, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide), ContinuousLinearMap.flip_apply, expand_left, expand_right,
    Slice.db, sub_add_eq_sub_sub]

theorem covAt_ofFormField (b : Basis ι ℝ E) (ha : SmoothMetric I a)
    (hx : chartAt E p p ∈ s.U) (hm : s.h = coefficients (chartAt E p) a)
    (hb : s.b =ᶠ[𝓝 (chartAt E p p)] coefficients (chartAt E p) k)
    (v : TangentSpace I p) :
    letI := tangent_finite I p
    let L := Tensor.modelDirection E p
    Tensor.covAt b ha (Tensor.ofFormField k) p v =
      Tensor.ofBilinear ((derivativeForm s (chartAt E p p) (L v)).toBilinForm.comp
        L.toLinearEquiv.toLinearMap L.toLinearEquiv.toLinearMap) := by
  letI := tangent_finite I p
  let L := Tensor.modelDirection E p
  have hL (i : ι) : L (Tensor.preferred b p i) = b i := L.apply_symm_apply _
  apply (Tensor.components (Tensor.preferred b p) 0 2).injective
  funext ij
  obtain ⟨P, Q⟩ := ij
  rw [Tensor.covAt, LinearEquiv.apply_symm_apply, Tensor.components_eq_evaluate,
    Tensor.ofBilinear_apply, LinearMap.BilinForm.comp_apply, ContinuousLinearMap.toBilinForm_apply]
  change Tensor.covarAt b a _ _ _ (L v) P Q = derivativeForm s _ (L v)
    (L (Tensor.preferred b p (Q 0))) (L (Tensor.preferred b p (Q 1)))
  rw [hL, hL, derivativeForm_apply]
  exact component_derivative b (chart_mem_maximalAtlas («I» := I) p)
    ((chartAt E p).map_source (mem_chart_source E p)) hx hm hb _ _ _

theorem derivative_ofFormField (b : Basis Spatial ℝ (TangentSpace I p))
    (ha : SmoothMetric I a) (hx : chartAt E p p ∈ s.U)
    (hm : s.h = coefficients (chartAt E p) a)
    (hb : s.b =ᶠ[𝓝 (chartAt E p p)] coefficients (chartAt E p) k) :
    tensorThree b (Tensor.covariantDerivative (finBasis ℝ E) ha (Tensor.ofFormField k) p) =
      derivative s (chartAt E p p) (b.map (Tensor.modelDirection E p).toLinearEquiv) := by
  letI := tangent_finite I p
  funext i j l
  let T := Tensor.covariantDerivative (finBasis ℝ E) ha (Tensor.ofFormField k) p
  have hi := Tensor.insert_basis b T i Fin.elim0 ![j,l]
  have he : (Fin.cons i ![j,l] : Fin 3 → Spatial) = ![i,j,l] := by
    funext a
    fin_cases a <;> rfl
  rw [he] at hi
  rw [tensorThree, ← hi]
  unfold T
  rw [Tensor.covariantDerivative_insert, covAt_ofFormField (finBasis ℝ E) ha hx hm hb]
  rw [Tensor.components_eq_evaluate, Tensor.ofBilinear_apply]
  rfl

end Local
end Curvature.DivCurl
