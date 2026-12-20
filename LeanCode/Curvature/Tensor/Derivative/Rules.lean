import Curvature.Tensor.Derivative.Moving

/-!
# Product and contraction rules for mixed tensors

Use the same frame at every time for the input and output arrays. The frame
need only be parallel at the base point of the calculation. All equalities are
pointwise on the prescribed open set.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Tensor

open Atlas Chart

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {p : M} {g : BilinearField 𝓘(ℝ, E) M} [Fintype ι] [DecidableEq ι] {r s r' s' : ℕ}
    {U : Set M} {F : Field E M r s} {X : TangentField E M} {b : Basis ι ℝ E}

local notation "I₀" => 𝓘(ℝ, E)

def movingEntries (b : Basis ι ℝ E) (g : BilinearField I₀ M) (X : TangentField E M) (p : M)
    (F : Field E M r s) (I : Fin r → ι) (J : Fin s → ι) (t : ℝ) : ℝ :=
  along b g (chartAt E p) (chartAt E p p) (modelDirection E p (X p)) F t I J

theorem moving_zero (b : Basis ι ℝ E) (g : BilinearField I₀ M) (X : TangentField E M) (p : M)
    (F : Field E M r s) (I : Fin r → ι) (J : Fin s → ι) :
    movingEntries b g X p F I J 0 = components (preferred b p) r s (F p) (I, J) := by
  have hc := chart_mem_maximalAtlas (I := I₀) (n := ∞) p
  simp only [movingEntries, along, motion_zero, ContinuousLinearMap.inverse_id,
    frameMatrix_id, act_one, zero_smul, add_zero, chartArray, Matrix.of_apply,
    inChart_apply b hc (mem_chart_source E p)]
  rfl

theorem moving_derivative (hg : SmoothMetric I₀ g) (X : TangentField E M)
    (hU : IsOpen U) (hu : p ∈ U) (hF : RegularOn b ∞ F U) (I : Fin r → ι) (J : Fin s → ι) :
    HasDerivAt (movingEntries b g X p F I J)
      (components (preferred b p) r s (covAlong b hg X F p) (I, J)) 0 := by
  simp only [covAlong, covAt, LinearEquiv.apply_symm_apply]
  exact (along_jet hg (chart_mem_maximalAtlas p) (mem_chart_source E p) hU hu hF _).deriv I J

theorem moving_basis (b : Basis ι ℝ E) (g : BilinearField I₀ M)
    (X : TangentField E M) (hU : IsOpen U) (hu : p ∈ U) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ q ∈ U, ∃ B : Basis ι ℝ (TangentSpace I₀ q),
      q = (chartAt E p).symm (chartAt E p p + t • modelDirection E p (X p)) ∧
      ∀ (r s : ℕ) (F : Field E M r s) I J,
        movingEntries b g X p F I J t = components B r s (F q) (I, J) :=
  along_components b g (chart_mem_maximalAtlas p) (mem_chart_source E p) hU hu _

theorem covAlong_product (hg : SmoothMetric I₀ g) (X : TangentField E M)
    {G : Field E M r' s'} (hU : IsOpen U) (hu : p ∈ U)
    (hF : RegularOn b ∞ F U) (hG : RegularOn b ∞ G U) :
    covAlong b hg X (fun q => product (F q) (G q)) p =
      product (covAlong b hg X F p) (G p) + product (F p) (covAlong b hg X G p) := by
  apply (components (preferred b p) _ _).injective
  funext ij
  obtain ⟨A, B⟩ := ij
  obtain ⟨⟨I, I'⟩, rfl⟩ := (Fin.appendEquiv r r').surjective A
  obtain ⟨⟨J, J'⟩, rfl⟩ := (Fin.appendEquiv s s').surjective B
  have d := (moving_derivative hg X hU hu hF I J).mul (moving_derivative hg X hU hu hG I' J')
  rw [moving_zero, moving_zero] at d
  rw [map_add, Pi.add_apply]
  change _ = components _ _ _ _ (Fin.append I I', Fin.append J J') +
    components _ _ _ _ (Fin.append I I', Fin.append J J')
  rw [product_components, product_components]
  refine (moving_derivative hg X hU hu (hF.product hG) (Fin.append I I') (Fin.append J J')).unique
    (d.congr_of_eventuallyEq ?_)
  filter_upwards [moving_basis b g X hU hu] with t ht
  obtain ⟨q, _, C, _, he⟩ := ht
  rw [Pi.mul_apply, he, he, he, product_components]

theorem covAlong_contract (hg : SmoothMetric I₀ g) (X : TangentField E M)
    {F : Field E M (r + 1) (s + 1)} (hU : IsOpen U) (hu : p ∈ U)
    (hF : RegularOn b ∞ F U) (i : Fin (r + 1)) (j : Fin (s + 1)) :
    covAlong b hg X (fun q => contract i j (F q)) p = contract i j (covAlong b hg X F p) := by
  apply (components (preferred b p) r s).injective
  funext ij
  obtain ⟨I, J⟩ := ij
  rw [contract_components]
  have d := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => moving_derivative hg X hU hu hF
    (i.insertNth (α := fun _ => ι) a I) (j.insertNth (α := fun _ => ι) a J)
  refine (moving_derivative hg X hU hu (hF.contract i j) I J).unique (d.congr_of_eventuallyEq ?_)
  filter_upwards [moving_basis b g X hU hu] with t ht
  obtain ⟨q, _, B, _, he⟩ := ht
  simp only [he, contract_components]

end Curvature.Tensor
