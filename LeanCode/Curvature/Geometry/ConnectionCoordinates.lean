import Curvature.Geometry.LeviCivita

/-!
# Coordinate and restriction formulas for the Levi-Civita connection

The directional derivative is recovered from one curve, allowing either
one-sided endpoint of any nontrivial interval. Coordinate vectors can also
be realized as constant-component fields in a chosen chart.
-/

open Filter Module Set IsManifold Bundle VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature

open Chart Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {χ ξ : OpenPartialHomeomorph M E} {p : M} {U : Set M}
    {X Y Z : TangentField E M} {g : BilinearField 𝓘(ℝ, E) M}

local notation "I" => 𝓘(ℝ, E)

namespace SmoothMetric

/-- Agreement along one curve determines the derivative in its tangent direction.
The derivative along the curve can be one-sided. -/
theorem vectorDerivative_curve (hg : SmoothMetric I g)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (hY : MDifferentiableAt I (I).tangent (T% Y) p)
    (hZ : MDifferentiableAt I (I).tangent (T% Z) p)
    {s : Set ℝ} (hs : OrdConnected s) (h0 : 0 ∈ s) {t : ℝ} (ht : t ∈ s) (hnt : t ≠ 0)
    {c : ℝ → M} (hc : c 0 = p) (hcont : ContinuousWithinAt c s 0)
    (u : TangentSpace I p) (hvel : HasDerivWithinAt (χ ∘ c) (differential hχ hp u) s 0)
    (he : ∀ᶠ r in 𝓝[s] 0, Y (c r) = Z (c r)) :
    hg.vectorDerivative Y p u = hg.vectorDerivative Z p u := by
  have hud := (uniqueDiffOn_uIcc hnt.symm _ left_mem_uIcc).mono (hs.uIcc_subset h0 ht)
  have he0 : Y p = Z p := by
    have H := he.self_of_nhdsWithin h0
    rwa [hc] at H
  have hEq : vectorCoords χ Y ∘ (χ ∘ c) =ᶠ[𝓝[s] 0] vectorCoords χ Z ∘ (χ ∘ c) := by
    have hp' : c 0 ∈ χ.source := hc.symm ▸ hp
    filter_upwards [hcont.preimage_mem_nhdsWithin (χ.open_source.mem_nhds hp'), he] with r hr hR
    simp only [Function.comp_apply, vectorCoords_apply hχ hr, hR]
  have hdy : DifferentiableAt ℝ (vectorCoords χ Y) ((χ ∘ c) 0) := by
    rw [Function.comp_apply, hc]
    exact differentiableAt_vectorCoords hχ hp hY
  have hdz : DifferentiableAt ℝ (vectorCoords χ Z) ((χ ∘ c) 0) := by
    rw [Function.comp_apply, hc]
    exact differentiableAt_vectorCoords hχ hp hZ
  have H := (hdy.hasFDerivAt.comp_hasDerivWithinAt 0 hvel).derivWithin hud
  have H' := ((hdz.hasFDerivAt.comp_hasDerivWithinAt 0 hvel).congr_of_eventuallyEq_of_mem
    hEq h0).derivWithin hud
  have hd := H.symm.trans H'
  rw [Function.comp_apply, hc] at hd
  apply (differential hχ hp).injective
  rw [hg.vectorDerivative_inChart hχ hp hY, hg.vectorDerivative_inChart hχ hp hZ, hd, he0]

/-- Christoffel symbols in a model basis, including the inverse-metric contraction. -/
theorem christoffel_components (hg : SmoothMetric I g)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E) (i j k : ι) :
    let G := coefficients χ g
    let x := χ p
    b.repr (christoffel G x (b i) (b j)) k =
      1 / 2 * ∑ l, (gram (G x) b)⁻¹ k l *
        (fderiv ℝ G x (b i) (b j) (b l) + fderiv ℝ G x (b j) (b i) (b l) -
          fderiv ℝ G x (b l) (b i) (b j)) := by
  have hG := hg.chart_metric hχ
  have hx := χ.map_source hp
  dsimp only
  rw [hG.coord_inverse_gram hx b, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [hG.christoffel_lower hx]
  ring

/-- The transformation formula with the second differential of the transition. -/
theorem christoffel_transition (hg : SmoothMetric I g)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hξ : ξ ∈ maximalAtlas I ∞ M)
    (hp : p ∈ χ.source) (hp' : p ∈ ξ.source) (u v : E) :
    let A := fderiv ℝ (ξ ∘ χ.symm) (χ p)
    christoffel (coefficients χ g) (χ p) u v =
      fderiv ℝ (χ ∘ ξ.symm) (ξ p)
        (christoffel (coefficients ξ g) (ξ p) (A u) (A v) +
          fderiv ℝ (fderiv ℝ (ξ ∘ χ.symm)) (χ p) u v) := by
  have hx : χ p ∈ χ.target ∩ χ.symm ⁻¹' ξ.source :=
    ⟨χ.map_source hp, show χ.symm (χ p) ∈ ξ.source by rwa [χ.left_inv hp]⟩
  have H := (hg.chart_pullback hχ hξ).christoffel_map hx u v
  rw [Function.comp_apply, χ.left_inv hp, add_comm] at H
  dsimp only
  rw [← H, transition_apply hξ hp' hχ hp, transition_apply hχ hp hξ hp',
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- The chart formula expanded in a basis at the point. -/
theorem cov_components (hg : SmoothMetric I g)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (hY : MDifferentiableAt I (I).tangent (T% Y) p) (X : TangentField E M)
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (k : ι) :
    let x := χ p
    let A := vectorCoords χ X x
    let B := vectorCoords χ Y x
    b.coord k (vectorCoords χ (hg.cov X Y) x) =
      (∑ i, b.repr A i * b.coord k (fderiv ℝ (vectorCoords χ Y) x (b i))) +
      ∑ i, ∑ j, b.repr A i * b.repr B j *
        b.coord k (christoffel (coefficients χ g) x (b i) (b j)) := by
  dsimp only
  rw [hg.cov_inChart hχ hp hY, vectorDeriv]
  conv_lhs =>
    rw [← b.sum_repr (vectorCoords χ X (χ p)), ← b.sum_repr (vectorCoords χ Y (χ p))]
  simp only [map_add, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end SmoothMetric

namespace Atlas

/-- A field with constant components in the chosen chart. -/
def constantField (χ : OpenPartialHomeomorph M E) (u : E) : TangentField E M :=
  fun p => (mfderiv I I χ p).inverse u

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem constantField_coords (hχ : χ ∈ maximalAtlas I ∞ M) (u : E) :
    EqOn (vectorCoords χ (constantField χ u)) (fun _ => u) χ.target := by
  intro z hz
  obtain ⟨p, hp, rfl⟩ := χ.surjOn hz
  rw [vectorCoords_apply hχ hp, constantField]
  exact (show (mfderiv I I χ p).IsInvertible from ⟨differential hχ hp, rfl⟩).self_apply_inverse u

theorem constantField_smooth (hχ : χ ∈ maximalAtlas I ∞ M) (u : E) :
    SmoothOn (constantField χ u) χ.source := by
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  apply (vectorCoords_regularAt_iff hχ hp (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).mp
  exact ((contDiffOn_const (c := u)).congr (constantField_coords hχ u)).contDiffAt
    (χ.open_target.mem_nhds (χ.map_source hp))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Each tangent vector is the velocity of a local smooth curve. -/
theorem exists_curve (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (u : TangentSpace I p) :
    ∃ c : ℝ → M, c 0 = p ∧ ContMDiffAt 𝓘(ℝ, ℝ) I ∞ c 0 ∧
      HasDerivAt (χ ∘ c) (differential hχ hp u) 0 := by
  let f (t : ℝ) := χ p + t • differential hχ hp u
  have hf : ContDiff ℝ ∞ f := contDiff_const.add (contDiff_id.smul contDiff_const)
  have he : f 0 = χ p := by simp [f]
  have hm : f 0 ∈ χ.target := he.symm ▸ χ.map_source hp
  refine ⟨χ.symm ∘ f, by rw [Function.comp_apply, he, χ.left_inv hp],
    (contMDiffAt_symm_of_mem_maximalAtlas hχ hm).comp 0
      (contMDiffAt_iff_contDiffAt.mpr hf.contDiffAt), ?_⟩
  have hd : HasDerivAt f (differential hχ hp u) 0 := by
    simpa [f] using ((hasDerivAt_id' (0 : ℝ)).smul_const (differential hχ hp u)).const_add (χ p)
  apply hd.congr_of_eventuallyEq
  filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds (χ.open_target.mem_nhds hm)]
    with t ht
  exact χ.right_inv ht

end Atlas

/-- Derivatives of constant coordinate fields recover the Christoffel coefficients. -/
theorem SmoothMetric.cov_constant (hg : SmoothMetric I g)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source) (u v : E) :
    differential hχ hp (hg.cov (constantField χ u) (constantField χ v) p) =
      christoffel (coefficients χ g) (χ p) u v := by
  have hx := χ.map_source hp
  have hv := ((constantField_smooth hχ v).contMDiffAt
    (χ.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have he : vectorCoords χ (constantField χ v) =ᶠ[𝓝 (χ p)] (fun _ => v) :=
    eventuallyEq_of_mem (χ.open_target.mem_nhds hx) (constantField_coords hχ v)
  rw [← vectorCoords_apply hχ hp, hg.cov_inChart hχ hp hv, vectorDeriv, he.fderiv_eq (𝕜 := ℝ),
    constantField_coords hχ u hx, constantField_coords hχ v hx]
  simp

end Curvature
