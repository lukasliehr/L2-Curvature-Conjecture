import Curvature.Geometry.AtlasConnection
import Curvature.Tensor.Derivative.Slots
import Curvature.Tensor.Insert

/-!
# Differentiating the Jacobian on an overlap

A chart change and its inverse are followed along the same curve.
The two derivative laws have interchanged connection matrices. The mixed
transformation law therefore applies simultaneously to all upper and lower
indices.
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

def frameMatrix (b : Basis ι ℝ E) (L : E →L[ℝ] E) : Matrix ι ι ℝ :=
  LinearMap.toMatrix b b L.toLinearMap

omit [FiniteDimensional ℝ E] in
theorem frameMatrix_apply (b : Basis ι ℝ E) (L : E →L[ℝ] E) (i j : ι) :
    frameMatrix b L i j = b.dualBasis i (L (b j)) := by
  rw [frameMatrix, LinearMap.toMatrix_apply, Module.Basis.dualBasis_apply]
  rfl

omit [FiniteDimensional ℝ E] in
theorem frameMatrix_comp (b : Basis ι ℝ E) (L A : E →L[ℝ] E) :
    frameMatrix b (L.comp A) = frameMatrix b L * frameMatrix b A :=
  LinearMap.toMatrix_comp b b b L.toLinearMap A.toLinearMap

omit [FiniteDimensional ℝ E] in
theorem frameMatrix_sub (b : Basis ι ℝ E) (L A : E →L[ℝ] E) :
    frameMatrix b (L - A) = frameMatrix b L - frameMatrix b A :=
  map_sub (LinearMap.toMatrix b b) L.toLinearMap A.toLinearMap

def gamma (b : Basis ι ℝ E) (g : BilinearField I₀ M) (χ : OpenPartialHomeomorph M E)
    (x v : E) : Matrix ι ι ℝ :=
  frameMatrix b (christoffel (coefficients χ g) x v)

def jacobian (b : Basis ι ℝ E) (χ ξ : OpenPartialHomeomorph M E) (x : E) : Matrix ι ι ℝ :=
  frameMatrix b (fderiv ℝ (ξ ∘ χ.symm) x)

def chartArray (b : Basis ι ℝ E) (χ : OpenPartialHomeomorph M E) (F : Field E M r s)
    (x : E) : Entries ι r s :=
  Matrix.of fun I J => inChart b χ F I J x

def directional (b : Basis ι ℝ E) (χ : OpenPartialHomeomorph M E) (F : Field E M r s)
    (x v : E) : Entries ι r s :=
  Matrix.of fun I J => fderiv ℝ (inChart b χ F I J) x v

def covarAt (b : Basis ι ℝ E) (g : BilinearField I₀ M) (χ : OpenPartialHomeomorph M E)
    (F : Field E M r s) (x v : E) : Entries ι r s :=
  covar (gamma b g χ x v) (chartArray b χ F x) (directional b χ F x v)

omit [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M] in
theorem jacobian_eq (b : Basis ι ℝ E) (hχ : χ ∈ maximalAtlas I₀ ∞ M)
    (hξ : ξ ∈ maximalAtlas I₀ ∞ M) (hp : p ∈ χ.source) (hp' : p ∈ ξ.source) :
    jacobian b χ ξ (χ p) = transition (coordinateBasis hχ hp b) (coordinateBasis hξ hp' b) := by
  ext a i
  rw [jacobian, frameMatrix_apply, transition_derivative]

omit [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M] in
theorem chartArray_change (b : Basis ι ℝ E) (hχ : χ ∈ maximalAtlas I₀ ∞ M)
    (hξ : ξ ∈ maximalAtlas I₀ ∞ M) (F : Field E M r s) (hp : p ∈ χ.source) (hp' : p ∈ ξ.source) :
    chartArray b ξ F (ξ p) = act (jacobian b χ ξ (χ p)) (jacobian b ξ χ (ξ p))
      (chartArray b χ F (χ p)) := by
  ext A B
  rw [act_apply]
  simp only [jacobian, frameMatrix_apply, chartArray, Matrix.of_apply]
  exact inChart_transition b F hχ hp hξ hp' A B

omit [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M] in
theorem chartArray_jet (b : Basis ι ℝ E) (hχ : χ ∈ maximalAtlas I₀ ∞ M)
    {F : Field E M r s} {U : Set M} (hU : IsOpen U) (hF : RegularOn b ∞ F U)
    (hp : p ∈ χ.source) (hu : p ∈ U) {c : ℝ → E} {v : E}
    (hc : HasDerivAt c v 0) (he : c 0 = χ p) :
    MatrixJet (fun t => chartArray b χ F (c t)) (chartArray b χ F (χ p))
      (directional b χ F (χ p) v) := by
  have hn := (χ.isOpen_inter_preimage_symm hU).mem_nhds
    (show c 0 ∈ χ.target ∩ χ.symm ⁻¹' U by
      rw [he]; exact ⟨χ.map_source hp, show χ.symm (χ p) ∈ U by rwa [χ.left_inv hp]⟩)
  refine ⟨by rw [he], fun I J => ?_⟩
  have h := (((hF χ hχ I J).contDiffAt hn).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt 0 hc
  rw [he] at h
  exact h

theorem jacobian_jet (b : Basis ι ℝ E) (hg : SmoothMetric I₀ g)
    (hχ : χ ∈ maximalAtlas I₀ ∞ M) (hξ : ξ ∈ maximalAtlas I₀ ∞ M)
    (hp : p ∈ χ.source) (hp' : p ∈ ξ.source) {c : ℝ → E} {v : E}
    (hc : HasDerivAt c v 0) (he : c 0 = χ p) :
    let w := fderiv ℝ (ξ ∘ χ.symm) (χ p) v
    let B := jacobian b χ ξ (χ p)
    MatrixJet (fun t => jacobian b χ ξ (c t)) B
      (B * gamma b g χ (χ p) v - gamma b g ξ (ξ p) w * B) := by
  let f := ξ ∘ χ.symm
  have hx : χ p ∈ χ.target ∩ χ.symm ⁻¹' ξ.source :=
    ⟨χ.map_source hp, show χ.symm (χ p) ∈ ξ.source by rwa [χ.left_inv hp]⟩
  have hP := hg.chart_pullback hχ hξ
  have hd : HasDerivAt ((fderiv ℝ f) ∘ c) (fderiv ℝ (fderiv ℝ f) (χ p) v) 0 := by
    have ha : DifferentiableAt ℝ (fderiv ℝ f) (c 0) := by
      rw [he]; exact (hP.contDiffAt_fderiv hx).differentiableAt (by simp)
    simpa only [he] using ha.hasFDerivAt.comp_hasDerivAt 0 hc
  have dEq : fderiv ℝ (fderiv ℝ f) (χ p) v =
      (fderiv ℝ f (χ p)).comp (christoffel (coefficients χ g) (χ p) v) -
      (christoffel (coefficients ξ g) (ξ p) (fderiv ℝ f (χ p) v)).comp (fderiv ℝ f (χ p)) := by
    ext z
    have h := hP.christoffel_map hx v z
    rw [Function.comp_apply, χ.left_inv hp] at h
    exact eq_sub_of_add_eq h.symm
  dsimp only
  unfold jacobian gamma
  rw [← frameMatrix_comp, ← frameMatrix_comp, ← frameMatrix_sub, ← dEq]
  refine ⟨by rw [he], fun i j => ?_⟩
  have dh := hd.clm_apply (hasDerivAt_const (0 : ℝ) (b j))
  simp only [ContinuousLinearMap.map_zero, add_zero] at dh
  simp only [frameMatrix_apply]
  exact (b.dualBasis i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 dh

/-- The extra derivatives of the transition matrices cancel the inhomogeneous
terms in the Christoffel rule. The output transforms as an ordinary tensor. -/
theorem covarAt_change (b : Basis ι ℝ E) (hg : SmoothMetric I₀ g)
    (hχ : χ ∈ maximalAtlas I₀ ∞ M) (hξ : ξ ∈ maximalAtlas I₀ ∞ M)
    {F : Field E M r s} {U : Set M} (hU : IsOpen U) (hF : RegularOn b ∞ F U)
    (hp : p ∈ χ.source) (hp' : p ∈ ξ.source) (hu : p ∈ U) (v : TangentSpace I₀ p) :
    covarAt b g ξ F (ξ p) (differential hξ hp' v) =
      act (jacobian b χ ξ (χ p)) (jacobian b ξ χ (ξ p))
        (covarAt b g χ F (χ p) (differential hχ hp v)) := by
  let c (t : ℝ) := χ p + t • differential hχ hp v
  let d := (ξ ∘ χ.symm) ∘ c
  have hc : HasDerivAt c (differential hχ hp v) 0 := by
    simpa [c] using ((hasDerivAt_id' (0 : ℝ)).smul_const (differential hχ hp v)).const_add (χ p)
  have ec : c 0 = χ p := by simp [c]
  have ed : d 0 = ξ p := by simp [d, ec, χ.left_inv hp]
  have hmem : c 0 ∈ χ.target ∩ χ.symm ⁻¹' ξ.source := by
    rw [ec]
    exact ⟨χ.map_source hp, show χ.symm (χ p) ∈ ξ.source by rwa [χ.left_inv hp]⟩
  have hd : HasDerivAt d (differential hξ hp' v) 0 := by
    have H := (((hg.chart_pullback hχ hξ).contDiffAt hmem).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt 0 hc
    rw [ec, Atlas.transition_apply hχ hp hξ hp', ContinuousLinearEquiv.symm_apply_apply] at H
    exact H
  have hb := jacobian_jet b hg hχ hξ hp hp' hc ec
  have ha := jacobian_jet b hg hξ hχ hp' hp hd ed
  dsimp only at ha hb
  rw [Atlas.transition_apply hχ hp hξ hp', ContinuousLinearEquiv.symm_apply_apply] at hb
  rw [Atlas.transition_apply hξ hp' hχ hp, ContinuousLinearEquiv.symm_apply_apply] at ha
  refine covar_transition hb ha (chartArray_jet b hχ hU hF hp hu hc ec)
    (chartArray_jet b hξ hU hF hp' hu hd ed) ?_
  filter_upwards [hc.continuousAt.eventually
    ((χ.isOpen_inter_preimage_symm ξ.open_source).eventually_mem hmem)] with t ht
  have he := chartArray_change b hχ hξ F (χ.map_target ht.1) ht.2
  rw [χ.right_inv ht.1] at he
  exact he

end Curvature.Tensor
