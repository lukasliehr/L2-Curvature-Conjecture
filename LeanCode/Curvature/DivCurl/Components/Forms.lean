import Curvature.DivCurl.Components.Derivative

/-!
# The derivative slots of a form field

The covariant derivative of an arbitrary covariant two-tensor in the preferred chart of a point.
It needs one derivative of the tensor there, and the new slot is the first.
-/

noncomputable section

open Module Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace Curvature.DivCurl
open Chart Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The covariant derivative of a form in coordinates, bilinear in the two old slots. -/
def formD (h Q : E → Chart.Form E) (x u : E) : Chart.Form E :=
  fderiv ℝ Q x u - (Q x).comp (christoffel h x u) - ((christoffel h x u).precomp ℝ).comp (Q x)

theorem formD_apply (h Q : E → Chart.Form E) (x u v w : E) : formD h Q x u v w =
    fderiv ℝ Q x u v w - Q x (christoffel h x u v) w - Q x v (christoffel h x u w) := rfl

variable [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {p : M} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a k : BilinearField 𝓘(ℝ,E) M}

local notation "I" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ E] in
private theorem expand (b : Basis ι ℝ E) (l : E →L[ℝ] ℝ) (u : E) :
    ∑ i, b.dualBasis i u * l (b i) = l u := by
  conv_rhs => rw [← b.sum_repr u]
  simp only [map_sum,map_smul,smul_eq_mul,Basis.dualBasis_apply]

private theorem component (b : Basis ι ℝ E)
    (hk : DifferentiableAt ℝ (coefficients (chartAt E p) k) (chartAt E p p)) (v : E)
    (P : Fin 0 → ι) (Q : Fin 2 → ι) :
    Tensor.covarAt b a (chartAt E p) (Tensor.ofFormField k) (chartAt E p p) v P Q =
      formD (coefficients (chartAt E p) a) (coefficients (chartAt E p) k) (chartAt E p p) v
        (b (Q 0)) (b (Q 1)) := by
  have ht := (chartAt E p).map_source (mem_chart_source E p)
  have he (A : Fin 2 → ι) : Tensor.inChart b (chartAt E p) (Tensor.ofFormField k) P A
      =ᶠ[𝓝 (chartAt E p p)] fun y => coefficients (chartAt E p) k y (b (A 0)) (b (A 1)) := by
    filter_upwards [(chartAt E p).open_target.mem_nhds ht] with y hy
    exact Tensor.inChart_ofFormField b (chart_mem_maximalAtlas («I» := I) p) k P A hy
  have hD := (hasFDerivAt_eval (hasFDerivAt_eval hk.hasFDerivAt (b (Q 0))) (b (Q 1))).fderiv
  rw [Tensor.covarAt_apply,(he Q).fderiv_eq (𝕜 := ℝ),hD]
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero,Fin.sum_univ_two,(he _).eq_of_nhds,
    Function.update_self,Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide),ContinuousLinearMap.flip_apply]
  have h := expand b ((coefficients (chartAt E p) k (chartAt E p p)).flip (b (Q 1)))
  simp only [ContinuousLinearMap.flip_apply] at h
  rw [formD_apply,expand b (coefficients (chartAt E p) k (chartAt E p p) (b (Q 0))),h]
  ring

/-- The three-slot components of the covariant derivative of a two-tensor. -/
theorem covariantDerivative_form (c : Basis ι ℝ E) (ha : SmoothMetric I a)
    (hk : DifferentiableAt ℝ (coefficients (chartAt E p) k) (chartAt E p p))
    (b : Basis Spatial ℝ (TangentSpace I p)) (i j l : Spatial) :
    let L := Tensor.modelDirection E p
    tensorThree b (Tensor.covariantDerivative c ha (Tensor.ofFormField k) p) i j l =
      formD (coefficients (chartAt E p) a) (coefficients (chartAt E p) k) (chartAt E p p)
        (L (b i)) (L (b j)) (L (b l)) := by
  letI := tangent_finite I p
  intro L
  have hL (i : ι) : L (Tensor.preferred c p i) = c i := L.apply_symm_apply _
  let T := Tensor.covariantDerivative c ha (Tensor.ofFormField k) p
  have hi := Tensor.insert_basis b T i Fin.elim0 ![j,l]
  have he : (Fin.cons i ![j,l] : Fin 3 → Spatial) = ![i,j,l] := by
    funext a
    fin_cases a <;> rfl
  rw [he] at hi
  have hc (v : TangentSpace I p) : Tensor.covAt c ha (Tensor.ofFormField k) p v =
      Tensor.ofBilinear ((formD (coefficients (chartAt E p) a) (coefficients (chartAt E p) k)
        (chartAt E p p) (L v)).toBilinForm.comp L.toLinearEquiv.toLinearMap
          L.toLinearEquiv.toLinearMap) := by
    apply (Tensor.components (Tensor.preferred c p) 0 2).injective
    funext ij
    obtain ⟨P,Q⟩ := ij
    rw [Tensor.covAt,LinearEquiv.apply_symm_apply,Tensor.components_eq_evaluate,
      Tensor.ofBilinear_apply,LinearMap.BilinForm.comp_apply,ContinuousLinearMap.toBilinForm_apply]
    refine (component c hk (L v) P Q).trans ?_
    change _ = formD _ _ _ (L v) (L (Tensor.preferred c p (Q 0))) (L (Tensor.preferred c p (Q 1)))
    rw [hL,hL]
  rw [tensorThree,← hi]
  unfold T
  rw [Tensor.covariantDerivative_insert,hc,Tensor.components_eq_evaluate,Tensor.ofBilinear_apply]
  rfl

end Curvature.DivCurl
