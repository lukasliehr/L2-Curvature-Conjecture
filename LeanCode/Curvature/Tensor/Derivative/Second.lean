import Curvature.Tensor.Derivative.Plug
import Curvature.Tensor.Derivative.Regular

/-!
# The derivative slot in the second covariant derivative

The direction `Y` is a field. In a moving chart the derivative of its
components and the first lower connection correction combine to give
the actual vector derivative `D_X Y`.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Tensor

open Atlas Chart

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r s : ℕ}

omit [DecidableEq ι] in
theorem MatrixJet.plug {W : ℝ → Entries ι r (s + 1)} {M D : Entries ι r (s + 1)}
    {y : ℝ → ι → ℝ} {a v : ι → ℝ} (h : MatrixJet W M D)
    (hy : y 0 = a) (hv : ∀ i, HasDerivAt (fun t => y t i) (v i) 0) :
    MatrixJet (fun t => Tensor.plug (y t) (W t)) (Tensor.plug a M)
      (Tensor.plug v M + Tensor.plug a D) := by
  refine ⟨by rw [hy, h.value], fun I J => ?_⟩
  simp only [Tensor.plug, Matrix.add_apply, Matrix.of_apply, ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  simpa only [hy, h.value] using! (hv i).mul (h.deriv I (Fin.cons i J))

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {χ : OpenPartialHomeomorph M E} {p : M}
    {g : BilinearField 𝓘(ℝ, E) M} {U : Set M} {X Y : TangentField E M} {b : Basis ι ℝ E}

local notation "I₀" => 𝓘(ℝ, E)

def vectorArray (b : Basis ι ℝ E) (χ : OpenPartialHomeomorph M E) (Y : TangentField E M)
    (x : E) (i : ι) : ℝ := b.dualBasis i (vectorCoords χ Y x)

def vectorDifferential (b : Basis ι ℝ E) (χ : OpenPartialHomeomorph M E)
    (Y : TangentField E M) (x v : E) (i : ι) : ℝ :=
  b.dualBasis i (fderiv ℝ (vectorCoords χ Y) x v)

omit [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M] in
theorem insert_chartArray (b : Basis ι ℝ E) (hχ : χ ∈ maximalAtlas I₀ ∞ M)
    (F : Field E M r (s + 1)) (Y : TangentField E M) {x : E} (hx : x ∈ χ.target) :
    chartArray b χ (fun q => insert 0 (Y q) (F q)) x =
      plug (vectorArray b χ Y x) (chartArray b χ F x) := by
  obtain ⟨p, hp, rfl⟩ := χ.surjOn hx
  ext I J
  simp only [chartArray, Matrix.of_apply, inChart_apply b hχ hp, insert_first, plug,
    vectorArray, vectorCoords_apply hχ hp, dual_coordinateBasis]
  rfl

theorem smooth_insert {F : Field E M r (s + 1)} (hU : IsOpen U) (hY : SmoothOn Y U)
    (hF : RegularOn b ∞ F U) : RegularOn b ∞ (fun q => insert 0 (Y q) (F q)) U := by
  intro χ hχ I J
  have H := vectorCoords_regularOn hχ (by simp) hU hY
  refine (ContDiffOn.sum (s := Finset.univ) fun i _ =>
    ((b.dualBasis i).toContinuousLinearMap.contDiff.comp_contDiffOn H).mul
      (hF χ hχ I (Fin.cons i J))).congr ?_
  intro x hx
  exact congrArg (fun A => A I J) (insert_chartArray b hχ F Y hx.1)

theorem cov_vectorArray (hg : SmoothMetric I₀ g) (b : Basis ι ℝ E)
    (hχ : χ ∈ maximalAtlas I₀ ∞ M) (hp : p ∈ χ.source) (hU : IsOpen U) (hu : p ∈ U)
    (X : TangentField E M) (hY : SmoothOn Y U) :
    let x := χ p
    let v := vectorCoords χ X x
    vectorArray b χ (hg.cov X Y) x = vectorDifferential b χ Y x v +
      (gamma b g χ x v).mulVec (vectorArray b χ Y x) := by
  funext k
  dsimp only [vectorArray, vectorDifferential, Pi.add_apply]
  rw [hg.cov_inChart hχ hp ((hY.contMDiffAt (hU.mem_nhds hu)).mdifferentiableAt (by simp)) X,
    vectorDeriv, map_add]
  congr 1
  let L := christoffel (coefficients χ g) (χ p) (vectorCoords χ X (χ p))
  simp only [Matrix.mulVec, dotProduct, gamma, frameMatrix_apply]
  exact (evaluation_sum b ((b.dualBasis k).comp L.toLinearMap) (vectorCoords χ Y (χ p))).symm

theorem directional_insert (hχ : χ ∈ maximalAtlas I₀ ∞ M) (hp : p ∈ χ.source)
    {F : Field E M r (s + 1)} (hU : IsOpen U) (hu : p ∈ U) (hY : SmoothOn Y U)
    (hF : RegularOn b ∞ F U) (v : E) :
    directional b χ (fun q => insert 0 (Y q) (F q)) (χ p) v =
      plug (vectorDifferential b χ Y (χ p) v) (chartArray b χ F (χ p)) +
      plug (vectorArray b χ Y (χ p)) (directional b χ F (χ p) v) := by
  let c (t : ℝ) := χ p + t • v
  have hc : HasDerivAt c v 0 := by
    simpa [c] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (χ p)
  have he : c 0 = χ p := by simp [c]
  have hmem : c 0 ∈ χ.target ∩ χ.symm ⁻¹' U := by
    rw [he]
    exact ⟨χ.map_source hp, show χ.symm (χ p) ∈ U by rwa [χ.left_inv hp]⟩
  have hn := (χ.isOpen_inter_preimage_symm hU).mem_nhds hmem
  have hvec := (((vectorCoords_regularOn hχ (by simp) hU hY).contDiffAt hn).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt 0 hc
  rw [he] at hvec
  have hd (i : ι) : HasDerivAt (fun t => vectorArray b χ Y (c t) i)
      (vectorDifferential b χ Y (χ p) v i) 0 :=
    (b.dualBasis i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hvec
  have hj := (chartArray_jet b hχ hU hF hp hu hc he).plug
    (y := fun t => vectorArray b χ Y (c t)) (congrArg (vectorArray b χ Y) he) hd
  refine ((chartArray_jet b hχ hU (smooth_insert hU hY hF) hp hu hc he).unique hj ?_).2
  filter_upwards [hc.continuousAt.eventually ((χ.isOpen_inter_preimage_symm hU).eventually_mem hmem)]
    with t ht
  exact insert_chartArray _ hχ F Y ht.1

theorem covAlong_chartArray (hg : SmoothMetric I₀ g)
    (hχ : χ ∈ maximalAtlas I₀ ∞ M) (hp : p ∈ χ.source)
    {F : Field E M r s} (hU : IsOpen U) (hu : p ∈ U) (hF : RegularOn b ∞ F U)
    (X : TangentField E M) :
    chartArray b χ (covAlong b hg X F) (χ p) =
      covarAt b g χ F (χ p) (vectorCoords χ X (χ p)) :=
  Matrix.ext fun I J => covAlong_inChart hg hχ hp hU hu hF X I J

theorem covAlong_insert (hg : SmoothMetric I₀ g) {F : Field E M r (s + 1)}
    (hU : IsOpen U) (hu : p ∈ U) (hF : RegularOn b ∞ F U)
    (X : TangentField E M) (hY : SmoothOn Y U) :
    covAlong b hg X (fun q => insert 0 (Y q) (F q)) p =
      insert 0 (hg.cov X Y p) (F p) + insert 0 (Y p) (covAlong b hg X F p) := by
  let χ := chartAt E p
  have hχ := chart_mem_maximalAtlas (I := I₀) (n := ∞) p
  have hp := mem_chart_source E p
  have ht := χ.map_source hp
  have eq : chartArray b χ (covAlong b hg X (fun q => insert 0 (Y q) (F q))) (χ p) =
      chartArray b χ (fun q => insert 0 (hg.cov X Y q) (F q)) (χ p) +
      chartArray b χ (fun q => insert 0 (Y q) (covAlong b hg X F q)) (χ p) := by
    rw [covAlong_chartArray hg hχ hp hU hu (smooth_insert hU hY hF),
      insert_chartArray _ hχ _ _ ht, insert_chartArray _ hχ _ _ ht,
      covAlong_chartArray hg hχ hp hU hu hF, cov_vectorArray hg b hχ hp hU hu X hY]
    unfold covarAt
    rw [directional_insert hχ hp hU hu hY hF, insert_chartArray _ hχ _ _ ht, covar_plug]
  apply (components (coordinateBasis hχ hp b) r s).injective
  funext ij
  obtain ⟨I, J⟩ := ij
  have H := congrArg (fun A => A I J) eq
  simp only [chartArray, Matrix.of_apply, Matrix.add_apply, χ, inChart_apply b hχ hp] at H
  rw [map_add, Pi.add_apply]
  exact H

/-- The extra slot introduced by the first derivative contributes the
connection correction on `Y`, including for a scalar input. -/
theorem covariantDerivative_twice (hg : SmoothMetric I₀ g) {F : Field E M r s}
    (hU : IsOpen U) (hu : p ∈ U) (hF : RegularOn b ∞ F U)
    (X : TangentField E M) (hY : SmoothOn Y U) :
    insert 0 (Y p) (insert 0 (X p) (covariantDerivative b hg (covariantDerivative b hg F) p)) =
      covAlong b hg X (covAlong b hg Y F) p - covAlong b hg (hg.cov X Y) F p := by
  have h := covAlong_insert hg hU hu (smooth_covariantDerivative hg hU hF) X hY
  have e : (fun q => insert 0 (Y q) (covariantDerivative b hg F q)) = covAlong b hg Y F :=
    funext fun q => covariantDerivative_insert b hg F q (Y q)
  rw [e, covariantDerivative_insert] at h
  rw [covariantDerivative_insert]
  exact eq_sub_of_add_eq' h.symm

end Curvature.Tensor
