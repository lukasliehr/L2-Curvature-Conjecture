import Curvature.Geometry.CapTransport.Components

/-!
# Common domain of metric and tensor extensions

For Lemma 137.7 (`st:zp-s208:cap-jets`) an arbitrary compatible
chart has an open metric extension, congruent at every point to the
metric at the chosen centre. The same domain can be used for all
components of the tensor.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Cap

open Chart Tensor

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {g : BilinearField I M} {p q : M}
    (ha : HasChartExtensions I I (id : M → M)) (A : SmoothChart I M)

def matrix (A : SmoothChart I M) (g : BilinearField I M) (x : E) : Form E :=
  let q := (A.chart.extend I).symm x
  pullForm (A.D q).inverse (g q)

include ha in
theorem matrix_apply (g : BilinearField I M) (hp : p ∈ A.chart.source)
    (u v : TangentSpace I p) :
    matrix A g (A.chart.extend I p) (A.D p u) (A.D p v) = g p u v := by
  have hw : p ∈ (A.chart.extend I).source := by rwa [A.chart.extend_source]
  unfold matrix
  rw [(A.chart.extend I).left_inv hw]
  change g p ((A.D p).inverse _) ((A.D p).inverse _) = _
  rw [(A.invertible ha hp).inverse_apply_self, (A.invertible ha hp).inverse_apply_self]

include ha in
theorem matrix_invertible (hg : SmoothMetric I g) (hp : p ∈ A.chart.source) :
    (matrix A g (A.chart.extend I p)).IsInvertible := by
  apply Form.invertible_of_injective
  intro u v huv
  obtain ⟨u, rfl⟩ := (A.invertible ha hp).surjective u
  obtain ⟨v, rfl⟩ := (A.invertible ha hp).surjective v
  apply congrArg (A.D p)
  apply hg.nondegenerate
  ext w
  rw [← matrix_apply ha A g hp, ← matrix_apply ha A g hp v, huv]

include ha in
/-- Congruence on a single open neighbourhood preserves either signature. -/
theorem metric_extension (hg : SmoothMetric I g) (hp : p ∈ A.chart.source) :
    ∃ (V : Set E) (G : E → Form E), A.chart.extend I p ∈ V ∧ IsMetricOn G V ∧
      EqOn G (matrix A g) ((A.chart.extend I).target ∩ V) ∧
      ∀ y ∈ V, ∃ P : E ≃ₗ[ℝ] E, ∀ u v, G y u v =
        matrix A g (A.chart.extend I p) (P u) (P v) := by
  let C := preferred ha p
  let T := (A.toCenter p hp).some
  obtain ⟨G, V, B⟩ := hg.local_extension p p (mem_extChartAt_source p)
  let U := T.domain ∩ T.f ⁻¹' V
  have ho : IsOpen U := T.smooth.continuousOn.isOpen_inter_preimage T.open_domain B.metric.isOpen
  have hx : A.chart.extend I p ∈ U :=
    ⟨T.mem, by rw [mem_preimage, T.agrees p hp T.mem]; exact B.mem⟩
  let L := fderiv ℝ T.f
  let F : E → Form E := fun y => pullForm (L y) (G (T.f y))
  have hs : ContDiffOn ℝ ∞ F U := by
    have hG := B.metric.smooth.comp (T.smooth.mono (show U ⊆ T.domain from inter_subset_left))
      inter_subset_right
    have hl : ContDiffOn ℝ ∞ L U :=
      (T.smooth.fderiv_of_isOpen T.open_domain (by simp)).mono inter_subset_left
    apply (Atlas.smooth_entries_iff (finBasis ℝ E)).mp
    intro i j
    exact (hG.clm_apply (hl.clm_apply contDiffOn_const)).clm_apply (hl.clm_apply contDiffOn_const)
  have he : EqOn F (matrix A g) ((A.chart.extend I).target ∩ U) := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := (A.chart.extend I).surjOn hy.1
    rw [A.chart.extend_source] at hq
    have hT : A.chart.extend I q ∈ T.domain := hy.2.1
    have hq' : q ∈ (extChartAt I p).source := by
      rw [extChartAt_source]
      exact T.mapsTo q hq hT
    have ht : T.f (A.chart.extend I q) = extChartAt I p q := T.agrees q hq hT
    have hv : extChartAt I p q ∈ V := ht ▸ (show T.f (A.chart.extend I q) ∈ V from hy.2.2)
    ext u v
    obtain ⟨u, rfl⟩ := (A.invertible ha hq).surjective u
    obtain ⟨v, rfl⟩ := (A.invertible ha hq).surjective v
    rw [matrix_apply ha A g hq]
    change G (T.f (A.chart.extend I q)) (fderiv ℝ T.f _ _) (fderiv ℝ T.f _ _) = _
    rw [ht, A.derivative C T hq hT, A.derivative C T hq hT]
    exact B.eval hq' hv _ _
  have hx' : A.chart.extend I p ∈ (A.chart.extend I).target ∩ U :=
    ⟨(A.chart.extend I).map_source (by rwa [A.chart.extend_source]), hx⟩
  obtain ⟨W, H, hw, hwu, hm, hH, hc⟩ := exists_metric_extension ho hx' hs
    (fun y hy u v => by rw [he hy]; exact hg.symm _ _ _)
    (by rw [he hx']; exact matrix_invertible ha A hg hp)
  exact ⟨W, H, hw, hm, fun y hy => (hH hy).trans
    (he ⟨hy.1, hwu hy.2⟩), fun y hy => by rw [← he hx']; exact hc y hy⟩

variable [Fintype ι] [DecidableEq ι] {r s : ℕ}

/-- An arbitrary choice of simultaneous extensions on an open set. -/
structure Rep (A : SmoothChart I M) (g : BilinearField I M) (b : Basis ι ℝ E)
    (F : Ambient I M r s) (p : M) where
  source : p ∈ A.chart.source
  domain : Set E
  mem : A.chart.extend I p ∈ domain
  metric : E → Form E
  tensor : E → Entries ι r s
  regular : IsMetricOn metric domain
  smooth : SmoothArray tensor domain
  metric_agrees : EqOn metric (matrix A g) ((A.chart.extend I).target ∩ domain)
  agrees : EqOn tensor (entries b F A) ((A.chart.extend I).target ∩ domain)

variable {b : Basis ι ℝ E} {F : Ambient I M r s}

include ha in
theorem exists_rep (hg : SmoothMetric I g) (hF : Coarea.RegularTensor I b ∞ F)
    (hp : p ∈ A.chart.source) :
    ∃ R : Rep A g b F p, ∀ y ∈ R.domain, ∃ P : E ≃ₗ[ℝ] E, ∀ u v,
      R.metric y u v = matrix A g (A.chart.extend I p) (P u) (P v) := by
  obtain ⟨V, G, hv, hG, he, hc⟩ := metric_extension ha A hg hp
  obtain ⟨W, X, ho, hw, hX, hx⟩ := array_extension b F A ha hF hp
  exact ⟨⟨hp, V ∩ W, ⟨hv, hw⟩, G, X, hG.mono (hG.isOpen.inter ho) inter_subset_left,
    fun i j => (hX i j).mono inter_subset_right, fun _ hy => he ⟨hy.1, hy.2.1⟩,
    fun _ hy => hx ⟨hy.1, hy.2.2⟩⟩, fun y hy => hc y hy.1⟩

namespace Rep

variable {A} (R : Rep A g b F p)

def recenter (hq : q ∈ A.chart.source) (hu : A.chart.extend I q ∈ R.domain) :
    Rep A g b F q :=
  ⟨hq, R.domain, hu, R.metric, R.tensor, R.regular, R.smooth, R.metric_agrees, R.agrees⟩

include ha in
theorem evaluate (u v : TangentSpace I p) :
    R.metric (A.chart.extend I p) (A.D p u) (A.D p v) = g p u v := by
  rw [R.metric_agrees ⟨(A.chart.extend I).map_source
    (by rw [A.chart.extend_source]; exact R.source), R.mem⟩]
  exact matrix_apply ha A g R.source u v

omit [IsManifold I ∞ M] in
theorem at_center : R.tensor (A.chart.extend I p) = entries b F A (A.chart.extend I p) :=
  R.agrees ⟨(A.chart.extend I).map_source (by rw [A.chart.extend_source]; exact R.source), R.mem⟩

end Rep
end Curvature.Cap
