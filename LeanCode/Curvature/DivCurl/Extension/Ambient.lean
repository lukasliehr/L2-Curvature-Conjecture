import Curvature.DivCurl.Extension.Collar

/-!
# An open Lorentzian extension agreeing to all orders

Lemma 135.7 (`st:fm206-1:boundary-geometry`). The open representative is
congruent to its value at the centre, so it remains Lorentzian. Every
statement about vanishing Ricci curvature below is on the original side.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.DivCurl.MaximalVacuum

open Chart Atlas

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o)
    {p : M} {a : N} {G : F → Form F} {V : Set F}

include h in
theorem lorentzian_extension (p : M) :
    ∃ (V : Set F) (G : F → Form F), MetricRepresentative J g (j p) (j p) G V ∧
      ∀ y ∈ V, ∃ B : Basis Slot ℝ F, Observer.LorentzFrame (G y).toBilinForm B 0 := by
  let a := j p
  have ha := mem_extChartAt_source (I := J) a
  obtain ⟨W, H, A, hc⟩ := exists_metricRepresentative J ha h.ambient.symm
    (h.ambient.nondegenerate a) (h.ambient.entries a a ha)
  refine ⟨W, H, A, fun y hy => ?_⟩
  obtain ⟨P, hP⟩ := hc y hy
  obtain ⟨D, hD⟩ := chartD_invertible J ha
  obtain ⟨b, hb⟩ := h.ambient.frame a
  let e := finCongr h.ambient_dim
  let B := b.reindex e
  have hB : Observer.LorentzFrame (g a).toBilinForm B 0 := by
    intro i k
    have he : e ⟨0, by have := h.ambient_dim; omega⟩ = (0 : Slot) := rfl
    unfold B
    rw [Basis.reindex_apply, Basis.reindex_apply, hb]
    simp only [Equiv.apply_eq_iff_eq, Equiv.symm_apply_eq, he]
  let L := D.toLinearEquiv.trans P.symm
  have ht (i : Slot) : P (L (B i)) = chartD J a a (B i) :=
    (P.apply_symm_apply _).trans (DFunLike.congr_fun hD (B i))
  refine ⟨B.map L, fun i k => ?_⟩
  rw [ContinuousLinearMap.toBilinForm_apply, Basis.map_apply, Basis.map_apply, hP, ht, ht,
    chartMetric_map J g ha]
  exact hB i k

include h in
theorem extension_ricci (A : MetricRepresentative J g a (j p) G V) (u v : F) :
    Chart.ricci G (extChartAt J a (j p)) u v = 0 := by
  obtain ⟨u, rfl⟩ := (chartD_invertible J A.source).surjective u
  obtain ⟨v, rfl⟩ := (chartD_invertible J A.source).surjective v
  rw [← h.ambient.ricciValue_on h.atlas A A.source A.mem, SmoothMetric.ricciValue,
    h.vacuum]
  rfl

theorem extension_jets (A : MetricRepresentative J g a (j p) G V)
    {z : N} (hz : z ∈ (extChartAt J a).source) (hy : extChartAt J a z ∈ V)
    (k : ℕ) (u : Fin (4 + k) → TangentSpace J z) :
    h.ambient.jet k z u =
      curvatureJet G k (extChartAt J a z) (fun i => chartD J a z (u i)) :=
  h.ambient.jet_on h.atlas A k hz hy u

omit [TopologicalSpace M] [FiniteDimensional ℝ E] [NormedSpace ℝ E] [ChartedSpace E M] [IsManifold J ∞ N] in
theorem extension_christoffel (A : MetricRepresentative J g a (j p) G V)
    {z : N} {H : F → Form F} {W : Set F} (B : MetricRepresentative J g a z H W)
    (hy : extChartAt J a z ∈ V) :
    christoffel G (extChartAt J a z) = christoffel H (extChartAt J a z) := by
  let s := (extChartAt J a).target ∩ (V ∩ W)
  have he : EqOn G H s := fun _ h =>
    (A.agrees ⟨h.1, h.2.1⟩).trans (B.agrees ⟨h.1, h.2.2⟩).symm
  exact A.metric.christoffel_eqOn B.metric
    ((uniqueDiffOn_extChartAt_target a).inter (A.metric.isOpen.inter B.metric.isOpen))
    (fun _ hz => hz.2.1) (fun _ hz => hz.2.2) he
    ⟨(extChartAt J a).map_source B.source, hy, B.mem⟩

end Curvature.DivCurl.MaximalVacuum
