import Curvature.Geometry.RicciFrames

/-!
# Inverse metric and its derivative

Part 2, `st:geometry:inverse-metric`. Work first with fixed covectors, then
specialize to the dual basis to recover the double sum in coordinates.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {U : Set E} {x : E}

/-- Evaluation of the inverse metric, with the two covectors in their given order. -/
def cometric (g : E → Form E) (x : E) (α β : Lin E ℝ) : ℝ := α ((g x).inverse β)

namespace IsMetricOn

theorem cometric_symm (hg : IsMetricOn g U) (hx : x ∈ U) (α β : Lin E ℝ) :
    cometric g x α β = cometric g x β α := by
  have H := hg.symm x hx ((g x).inverse α) ((g x).inverse β)
  rw [(hg.invertible x hx).self_apply_inverse, (hg.invertible x hx).self_apply_inverse] at H
  exact H

theorem smooth_cometric [CompleteSpace E] (hg : IsMetricOn g U) (α β : Lin E ℝ) :
    ContDiffOn ℝ ∞ (fun y => cometric g y α β) U :=
  α.contDiff.comp_contDiffOn (hg.smooth_inverse.clm_apply contDiffOn_const)

/-- Differentiate the raising map by applying the product rule to the identity
of endomorphisms on the dual space. -/
theorem inverse_deriv [CompleteSpace E] (hg : IsMetricOn g U)
    (hx : x ∈ U) (u : E) (α : Lin E ℝ) :
    fderiv ℝ (fun y => (g y).inverse) x u α =
      -(g x).inverse (fderiv ℝ g x u ((g x).inverse α)) := by
  have h₁ := ((hg.smooth.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt
  have h₂ := ((hg.smooth_inverse.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt
  have H := hasFDerivAt_unique_on (hg.isOpen.uniqueDiffOn _ hx) hx
    (h₁.clm_apply (hasFDerivAt_eval h₂ α)) (hasFDerivAt_const α x)
    (fun y hy => (hg.invertible y hy).self_apply_inverse α)
  have he : g x (fderiv ℝ (fun y => (g y).inverse) x u α) +
      fderiv ℝ g x u ((g x).inverse α) = 0 := DFunLike.congr_fun H u
  apply (hg.invertible x hx).injective
  rw [map_neg, (hg.invertible x hx).self_apply_inverse]
  exact eq_neg_of_add_eq_zero_left he

theorem cometric_deriv [CompleteSpace E] (hg : IsMetricOn g U)
    (hx : x ∈ U) (u : E) (α β : Lin E ℝ) :
    fderiv ℝ (fun y => cometric g y α β) x u =
      -fderiv ℝ g x u ((g x).inverse α) ((g x).inverse β) := by
  have h := ((hg.smooth_inverse.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt
  have h' := α.hasFDerivAt.comp x (hasFDerivAt_eval h β)
  have H : fderiv ℝ (fun y => cometric g y α β) x u =
      α (fderiv ℝ (fun y => (g y).inverse) x u β) := DFunLike.congr_fun h'.fderiv u
  rw [H, hg.inverse_deriv hx, map_neg, ← hg.fderiv_symm hx u ((g x).inverse β)]
  exact congrArg Neg.neg (hg.cometric_symm hx α _)

variable [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem cometric_eq_inv_gram (hg : IsMetricOn g U) (hx : x ∈ U)
    (b : Basis ι ℝ E) (i j : ι) :
    cometric g x (b.coord i).toContinuousLinearMap (b.coord j).toContinuousLinearMap =
      (gram (g x) b)⁻¹ i j := by
  change b.repr ((g x).inverse (b.coord j).toContinuousLinearMap) i = _
  rw [hg.coord_inverse_gram hx b, (hg.invertible x hx).self_apply_inverse]
  have h (k : ι) : (b.coord j).toContinuousLinearMap (b k) = if k = j then 1 else 0 := by
    change b.repr (b k) j = _
    simp [Finsupp.single_apply]
  simp [h]

theorem smooth_inverse_entry (hg : IsMetricOn g U) (b : Basis ι ℝ E) (i j : ι) :
    ContDiffOn ℝ ∞ (fun y => (gram (g y) b)⁻¹ i j) U := by
  letI := FiniteDimensional.complete ℝ E
  exact (hg.smooth_cometric (b.coord i).toContinuousLinearMap (b.coord j).toContinuousLinearMap).congr
    (fun _ hy => (hg.cometric_eq_inv_gram hy b i j).symm)

/-- Equation `sc:geometry:inverse-derivative` with an arbitrary direction `u`.
Taking `u = b k` gives the partial derivative in the manuscript. -/
theorem inverse_entry_deriv (hg : IsMetricOn g U) (hx : x ∈ U)
    (b : Basis ι ℝ E) (u : E) (i j : ι) :
    fderiv ℝ (fun y => (gram (g y) b)⁻¹ i j) x u =
      -∑ a, ∑ c, (gram (g x) b)⁻¹ i a * (gram (g x) b)⁻¹ j c *
        fderiv ℝ (fun y => g y (b a) (b c)) x u := by
  letI := FiniteDimensional.complete ℝ E
  let α (i : ι) := (b.coord i).toContinuousLinearMap
  have he : (fun y => (gram (g y) b)⁻¹ i j) =ᶠ[𝓝 x] fun y => cometric g y (α i) (α j) := by
    filter_upwards [hg.isOpen.mem_nhds hx] with y hy
    exact (hg.cometric_eq_inv_gram hy b i j).symm
  have hc (i k : ι) : b.repr ((g x).inverse (α i)) k = (gram (g x) b)⁻¹ i k :=
    (hg.cometric_eq_inv_gram hx b k i).trans (hg.inverse_gram_symm hx b k i)
  have hd := ((hg.smooth.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt
  rw [he.fderiv_eq (𝕜 := ℝ), hg.cometric_deriv hx]
  conv_lhs =>
    rw [← b.sum_repr ((g x).inverse (α i)), ← b.sum_repr ((g x).inverse (α j))]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum, hc]
  rw [Finset.sum_comm]
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [(hasFDerivAt_eval (hasFDerivAt_eval hd (b a)) (b c)).fderiv,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply]
  ring

end IsMetricOn

end Curvature.Chart

namespace Curvature.SmoothMetric

open Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {g : BilinearField I M} (hg : SmoothMetric I g) {p a : M}

include hg

/-- The lowering map is a continuous linear isomorphism on the actual tangent
space, also when the manifold has a boundary. -/
theorem invertible (p : M) : (g p).IsInvertible := by
  obtain ⟨e, _⟩ := chartD_invertible I (mem_extChartAt_source p)
  letI : T2Space (TangentSpace I p) := e.toHomeomorph.isEmbedding.t2Space
  letI : FiniteDimensional ℝ (TangentSpace I p) := e.symm.toLinearEquiv.finiteDimensional
  have he : finrank ℝ (TangentSpace I p) = finrank ℝ (TangentSpace I p →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := TangentSpace I p)).symm.trans
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := TangentSpace I p) (F' := ℝ)).finrank_eq
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (g p).toLinearMap) he).mp (hg.nondegenerate p)
  exact ⟨(LinearEquiv.ofBijective (g p).toLinearMap
    ⟨hg.nondegenerate p, hs⟩).toContinuousLinearEquiv, rfl⟩

/-- Raising an index commutes with the coordinate identification. -/
theorem inverse_map {G : E → Form E} {U : Set E} (hG : MetricRepresentative I g a p G U)
    (α : Lin E ℝ) :
    chartD I a p ((g p).inverse (α.comp (chartD I a p))) =
      (G (extChartAt I a p)).inverse α := by
  apply (hG.metric.invertible _ hG.mem).injective
  ext u
  obtain ⟨u, rfl⟩ := (chartD_invertible I hG.source).surjective u
  rw [hG.eval hG.source hG.mem, (hg.invertible p).self_apply_inverse,
    (hG.metric.invertible _ hG.mem).self_apply_inverse]
  rfl

/-- In the dual basis the inverse tensor has the inverse-matrix components. -/
theorem inverse_entry {G : E → Form E} {U : Set E} (hG : MetricRepresentative I g a p G U)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E) (i j : ι) :
    (b.coord i).toContinuousLinearMap (chartD I a p
      ((g p).inverse ((b.coord j).toContinuousLinearMap.comp (chartD I a p)))) =
      (gram (G (extChartAt I a p)) b)⁻¹ i j := by
  rw [hg.inverse_map hG]
  exact hG.metric.cometric_eq_inv_gram hG.mem b i j

end Curvature.SmoothMetric
