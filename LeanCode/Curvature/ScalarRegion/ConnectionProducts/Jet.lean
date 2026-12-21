import Curvature.Cartan.Slab

/-!
# The local mixed derivative of a curvature jet

For `st:fm187-1:connection-products` and `jet:commute`, identify
the derivative on a capped manifold with the next all-covariant
curvature jet. Every direction is ambient, including over a leaf.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.ScalarRegion.ConnectionProducts
open Tensor Chart Cap

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [Fintype ι] [DecidableEq ι] {g : BilinearField I M}
    (ha : HasChartExtensions I I (id : M → M)) (hg : SmoothMetric I g)
    (b : Basis ι ℝ E)

private def jetArray (G : E → Chart.Form E) (n : ℕ) (x : E) : Entries ι 0 (4 + n) :=
  Matrix.of fun _ j => curvatureJet G n x (b ∘ j)

private def jetRep (n : ℕ) {p : M} {U : Set E} {G : E → Chart.Form E}
    (hG : MetricRepresentative I g p p G U) :
    Rep (preferred ha p) g b (hg.jetTensor n) p := by
  letI := FiniteDimensional.complete ℝ E
  let C := preferred ha p
  refine ⟨mem_chart_source _ _,U,hG.mem,G,jetArray b G n,hG.metric,?_,hG.agrees,?_⟩
  · intro _ j
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (4+n) => E) ℝ
      (b ∘ j)).contDiff.comp_contDiffOn (hG.metric.smooth_curvatureJet n)
  · intro x hx
    obtain ⟨q,hq,rfl⟩ := (extChartAt I p).surjOn hx.1
    have hc : q ∈ C.chart.source := by rwa [extChartAt_source] at hq
    have h₀ : (fun i => chartD I p q (C.basis ha hc b i)) = b :=
      funext fun _ => C.D_basis ha hc b _
    letI := tangent_finite I q
    ext i j
    erw [entries_apply b _ C ha hc,components_eq_evaluate,← covariant_apply,
      SmoothMetric.jetTensor,LinearEquiv.apply_symm_apply]
    have he := hg.jet_on ha hG n hq hx.2 (C.basis ha hc b ∘ j)
    have ht : (fun i => chartD I p q ((C.basis ha hc b ∘ j) i)) = b ∘ j :=
      funext fun k => congrFun h₀ (j k)
    rw [ht] at he
    exact he.symm

omit [FiniteDimensional ℝ E] in
private theorem change_slot {n : ℕ} (T : E [×n]→L[ℝ] ℝ)
    (j : Fin n → ι) (i : Fin n) (w : E) :
    T (Function.update (b ∘ j) i w) =
      ∑ a, b.dualBasis a w * T (b ∘ Function.update j i a) := by
  let L := T.toMultilinearMap.toLinearMap (b ∘ j) i
  have he := congrArg L (b.sum_repr w)
  simp only [map_sum,map_smul,smul_eq_mul] at he
  rw [← show L w = T (Function.update (b ∘ j) i w) from rfl,← he]
  exact Finset.sum_congr rfl fun a _ => by rw [Function.comp_update,Basis.dualBasis_apply]; rfl

private theorem next_array {G : E → Chart.Form E} {U : Set E} (hG : IsMetricOn G U) (n : ℕ)
    {x : E} (hx : x ∈ U) (i : Fin 0 → ι) (j : Fin (4+n+1) → ι) :
    advance b G (jetArray b G n) x i j = jetArray b G (n+1) x i j := by
  letI := FiniteDimensional.complete ℝ E
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (4+n) => E) ℝ (b ∘ Fin.tail j)
  have hc := ((hG.smooth_curvatureJet n).contDiffAt (hG.isOpen.mem_nhds hx)).differentiableAt
    (by simp)
  have hd : fderiv ℝ (fun z => jetArray b G n z i (Fin.tail j)) x =
      L.comp (fderiv ℝ (curvatureJet G n) x) :=
    (L.hasFDerivAt.comp x hc.hasFDerivAt).fderiv
  rw [advance,Matrix.of_apply,corrected_apply,hd]
  change _ = covDeriv (christoffel G) (curvatureJet G n) x (b ∘ j)
  rw [covDeriv_apply]
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  exact congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun a _ =>
    (change_slot b (curvatureJet G n x) (Fin.tail j) a _).symm)

theorem derivative_jet (n : ℕ) :
    localDerivative ha g b (hg.jetTensor n) = hg.jetTensor (n+1) := by
  funext p
  obtain ⟨G,U,hG⟩ := hg.local_extension p p (mem_extChartAt_source p)
  let A := preferred ha p
  let R := jetRep ha hg b n hG
  let S := jetRep ha hg b (n+1) hG
  have hx : p ∈ A.chart.source := R.source
  apply (components (A.basis ha hx b) 0 (4+n+1)).injective
  funext ⟨i,j⟩
  rw [R.localDerivative_eq ha,Rep.value,LinearEquiv.apply_symm_apply]
  refine Eq.trans (next_array b hG.metric n hG.mem i j) ?_
  exact (congrArg (fun T => T i j) S.at_center).trans
    (entries_apply b _ A ha hx i j)

end Curvature.ScalarRegion.ConnectionProducts
