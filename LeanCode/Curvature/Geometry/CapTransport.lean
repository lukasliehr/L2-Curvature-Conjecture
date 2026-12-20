import Curvature.Geometry.CapTransport.Jets

/-!
# Ambient jets at a cap

Lemma 137.7 (`st:zp-s208:cap-jets`). The open representative of the
metric is congruent to the original form at the centre, and therefore
has the same signature. The connection obeys the inhomogeneous chart
rule. All tensor derivatives obey the full mixed tensor transition law.

The restriction formulas apply to any smooth map, hence to an embedded
boundaryless leaf in a face. Only the base point is restricted. Inputs
can still be transverse to the face, including in the derivative slots.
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
    [Fintype ι] [DecidableEq ι] {r s : ℕ} {p : M}
    {g : BilinearField I M} {b : Basis ι ℝ E} {F : Ambient I M r s}
    {A B : SmoothChart I M}
    (ha : HasChartExtensions I I (id : M → M)) (hg : SmoothMetric I g)
    (hF : Coarea.RegularTensor I b ∞ F)

namespace Rep

variable (R : Rep A g b F p)

omit [IsManifold I ∞ M] in
/-- The Christoffel coefficients are independent of the metric extension
on the entire part of the overlap belonging to the original chart. -/
theorem connection_unique (T : Rep A g b F p) :
    EqOn (christoffel R.metric) (christoffel T.metric)
      ((A.chart.extend I).target ∩ (R.domain ∩ T.domain)) :=
  R.regular.christoffel_eqOn T.regular
    (A.unique.inter (R.regular.isOpen.inter T.regular.isOpen))
    (fun _ hx => hx.2.1) (fun _ hx => hx.2.2)
    fun _ hx => (R.metric_agrees ⟨hx.1, hx.2.1⟩).trans
      (T.metric_agrees ⟨hx.1, hx.2.2⟩).symm

include ha in
theorem connection_transition (T : Rep B g b F p) (P : Change I A.chart B.chart p) (u v : E) :
    let x := A.chart.extend I p
    fderiv ℝ P.f x (christoffel R.metric x u v) =
      fderiv ℝ (fderiv ℝ P.f) x u v + christoffel T.metric (B.chart.extend I p)
        (fderiv ℝ P.f x u) (fderiv ℝ P.f x v) := by
  obtain ⟨_, hx, _, _, h⟩ := R.pullback T ha P
  have he := h.christoffel_map hx u v
  rwa [P.agrees p R.source P.mem] at he

include ha hF in
/-- All curvature jets computed in this chart are the geometric ambient
jets, with no restriction on the arguments. -/
theorem curvature_eq (k : ℕ) (u : Fin (4 + k) → TangentSpace I p) :
    curvatureJet R.metric k (A.chart.extend I p) (fun i => A.D p (u i)) =
      hg.jet k p u := by
  let C := preferred ha p
  let T := chosen ha hg hF p
  let P := (A.toCenter p R.source).some
  obtain ⟨_, hx, _, _, hP⟩ := R.pullback T ha P
  have hC : MetricRepresentative I g p p T.metric T.domain := by
    refine ⟨mem_extChartAt_source p, T.mem, T.regular, ?_⟩
    exact T.metric_agrees
  have he (v : TangentSpace I p) :
      fderiv ℝ P.f (A.chart.extend I p) (A.D p v) = chartD I p p v :=
    A.derivative C P R.source P.mem v
  rw [hP.curvatureJet_map _ hx, P.agrees p R.source P.mem, hg.jet_eq ha hC k]
  simp only [he]
  rfl

end Rep

section Restriction

variable {V K S : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace K] {L : ModelWithCorners ℝ V K}
    [TopologicalSpace S] [ChartedSpace K S]
    {j : S → M} {z : S}

/-- Restrict the field along the inclusion while retaining the whole
ambient tangent space at the image point. -/
def restrictedJet (j : S → M) (k : ℕ) (z : S) :
    Tensor (TangentSpace I (j z)) r (s + k) :=
  (jets ha hg hF k).val (j z)

omit [TopologicalSpace S] [ChartedSpace K S] in
theorem restriction_components (R : Rep A g b F (j z)) (k : ℕ)
    (u : Fin r → Dual ℝ (TangentSpace I (j z))) (v : Fin (s + k) → TangentSpace I (j z)) :
    let c := A.basis ha R.source b
    Tensor.evaluate u v (restrictedJet ha hg hF j k z) =
      ∑ i : Fin r → ι, ∑ l : Fin (s + k) → ι,
        iterate b R.metric R.tensor k (A.chart.extend I (j z)) i l *
          ((∏ a, u a (c (i a))) * ∏ a, c.dualBasis (l a) (v a)) := by
  dsimp only
  unfold restrictedJet
  conv_lhs => rw [Tensor.expansion (A.basis ha R.source b) ((jets ha hg hF k).val (j z))]
  simp only [map_sum, map_smul, smul_eq_mul, evaluate_elementary, Function.comp_apply,
    R.jet_components ha hg hF]

/-- Every restricted component is smooth as a function of the leaf point. -/
theorem restriction_smooth (hj : ContMDiff L I ∞ j) (R : Rep A g b F (j z))
    (k : ℕ) (i : Fin r → ι) (l : Fin (s + k) → ι) :
    ContMDiffAt L 𝓘(ℝ) ∞
      (fun y => entries b (jets ha hg hF k).val A (A.chart.extend I (j y)) i l) z := by
  have hc := (OpenPartialHomeomorph.contMDiffOn_extend A.member).contMDiffAt
    (A.chart.open_source.mem_nhds R.source)
  have he := ((R.smooth.iterate R.regular b k i l).contDiffAt
    (R.regular.isOpen.mem_nhds R.mem)).contMDiffAt
  have hd := hc.comp z (hj z)
  apply (he.comp z hd).congr_of_eventuallyEq
  filter_upwards [hj.continuous.continuousAt.preimage_mem_nhds
    (A.chart.open_source.mem_nhds R.source),
    hd.continuousAt.preimage_mem_nhds (R.regular.isOpen.mem_nhds R.mem)] with y hy hU
  have hm : j y ∈ (A.chart.extend I).source := by rwa [A.chart.extend_source]
  exact (congrArg (fun X => X i l) (R.jets_agree ha hg hF k
    ⟨(A.chart.extend I).map_source hm, hU⟩)).symm

omit [IsManifold I ∞ M] in
/-- The restricted connection coefficients still act on the two full
ambient vector arguments. -/
theorem restriction_connection (hj : ContMDiff L I ∞ j) (R : Rep A g b F (j z)) :
    ContMDiffAt L 𝓘(ℝ, Lin E (Lin E E)) ∞
      (fun y => christoffel R.metric (A.chart.extend I (j y))) z := by
  letI := FiniteDimensional.complete ℝ E
  have hc := (OpenPartialHomeomorph.contMDiffOn_extend A.member).contMDiffAt
    (A.chart.open_source.mem_nhds R.source)
  exact (R.regular.smooth_christoffel.contDiffAt
    (R.regular.isOpen.mem_nhds R.mem)).contMDiffAt.comp z (hc.comp z (hj z))

end Restriction
end Curvature.Cap
