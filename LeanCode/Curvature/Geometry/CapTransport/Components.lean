import Curvature.Geometry.CapTransport.Atlas

/-!
# Simultaneous extensions of the mixed tensor components

A finite intersection first gives one extension domain in a preferred
chart. On a maximal-atlas chart the two smooth transition representatives
give a new open array by the mixed transformation law. Agreement is
proved only where coordinates come from the original manifold.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Cap

open Tensor Chart

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [Fintype ι] [DecidableEq ι] {r s : ℕ}

abbrev Ambient (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (r s : ℕ) := ∀ p : M, Tensor (TangentSpace I p) r s

variable (b : Basis ι ℝ E) (F : Ambient I M r s) (A B : SmoothChart I M) {p q : M}

/-- Entry arrays evaluated in the original tangent and dual spaces. -/
def entries (x : E) : Entries ι r s :=
  let q := (A.chart.extend I).symm x
  Matrix.of fun i j => Tensor.evaluate
    (fun k => (b.dualBasis (i k)).comp (A.D q).toLinearMap)
    (fun l => (A.D q).inverse (b (j l))) (F q)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    (ha : HasChartExtensions I I (id : M → M))

theorem entries_apply (hp : p ∈ A.chart.source) (i : Fin r → ι) (j : Fin s → ι) :
    entries b F A (A.chart.extend I p) i j =
      components (A.basis ha hp b) r s (F p) (i, j) := by
  have hw : p ∈ (A.chart.extend I).source := by rwa [A.chart.extend_source]
  unfold entries
  rw [(A.chart.extend I).left_inv hw, Matrix.of_apply, components_eq_evaluate]
  simp only [Function.comp_def, SmoothChart.basis_apply, SmoothChart.dual_apply]

include ha in
theorem entries_change (R : Change I A.chart B.chart p) (T : Change I B.chart A.chart p)
    (hq : q ∈ A.chart.source) (hq' : q ∈ B.chart.source)
    (hu : A.chart.extend I q ∈ R.domain) (hv : B.chart.extend I q ∈ T.domain) :
    entries b F B (B.chart.extend I q) =
      Tensor.act (frameMatrix b (fderiv ℝ R.f (A.chart.extend I q)))
        (frameMatrix b (fderiv ℝ T.f (B.chart.extend I q))) (entries b F A (A.chart.extend I q)) := by
  rw [A.transition_eq B ha R b hq hq' hu, B.transition_eq A ha T b hq' hq hv]
  ext i j
  rw [act_apply, entries_apply b F B ha hq', components_transition (A.basis ha hq b)]
  simp only [entries_apply b F A ha hq]

omit [FiniteDimensional ℝ E] in
theorem preferred_array_extension (hF : Coarea.RegularTensor I b ∞ F) (p : M) :
    ∃ (U : Set E) (X : E → Entries ι r s), IsOpen U ∧ extChartAt I p p ∈ U ∧
      SmoothArray X U ∧ EqOn X (entries b F (preferred ha p)) ((extChartAt I p).target ∩ U) := by
  have hc := hF p (extChartAt I p p) (mem_extChartAt_target _)
  unfold Coarea.ExtendsAt at hc
  choose Y V ho hp hs he using hc
  let U := ⋂ i, ⋂ j, V i j
  have hu (i j) : U ⊆ V i j := fun _ h => mem_iInter.mp (mem_iInter.mp h i) j
  refine ⟨U, fun x => Matrix.of fun i j => Y i j x,
    isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite (ho i)),
    mem_iInter.mpr (fun i => mem_iInter.mpr (hp i)), fun i j => (hs i j).mono (hu i j), ?_⟩
  intro x hx
  exact Matrix.ext fun i j => he i j ⟨hx.1, hu i j hx.2⟩

include ha in
/-- Smoothness in every boundary chart with smooth ambient changes.
The forward and backward extensions are independently chosen. -/
theorem array_extension (hF : Coarea.RegularTensor I b ∞ F) (hp : p ∈ A.chart.source) :
    ∃ (U : Set E) (X : E → Entries ι r s), IsOpen U ∧ A.chart.extend I p ∈ U ∧
      SmoothArray X U ∧ EqOn X (entries b F A) ((A.chart.extend I).target ∩ U) := by
  let C := preferred ha p
  let R := (A.fromCenter p hp).some
  let T := (A.toCenter p hp).some
  obtain ⟨V, Y, hv, hc, hY, he⟩ := preferred_array_extension b F ha hF p
  let U := T.domain ∩ T.f ⁻¹' (V ∩ R.domain)
  have ho : IsOpen U := T.smooth.continuousOn.isOpen_inter_preimage T.open_domain
    (hv.inter R.open_domain)
  have hu : A.chart.extend I p ∈ U :=
    ⟨T.mem, by rw [mem_preimage, T.agrees p hp T.mem]; exact ⟨hc, R.mem⟩⟩
  have ht := T.smooth.mono (show U ⊆ T.domain from inter_subset_left)
  have hy : SmoothArray (Y ∘ T.f) U :=
    fun i j => (hY i j).comp ht fun _ h => h.2.1
  have hR : ContDiffOn ℝ ∞ ((fderiv ℝ R.f) ∘ T.f) U :=
    (R.smooth.fderiv_of_isOpen R.open_domain (by simp)).comp ht fun _ h => h.2.2
  have hT : ContDiffOn ℝ ∞ (fderiv ℝ T.f) U :=
    (T.smooth.fderiv_of_isOpen T.open_domain (by simp)).mono inter_subset_left
  refine ⟨U, _, ho, hu, hy.act b hR hT, ?_⟩
  intro x hx
  obtain ⟨q, hq, rfl⟩ := (A.chart.extend I).surjOn hx.1
  rw [A.chart.extend_source] at hq
  have hqT : A.chart.extend I q ∈ T.domain := hx.2.1
  have hr : C.chart.extend I q ∈ V ∩ R.domain := by
    rw [show C.chart = chartAt H p from rfl, ← T.agrees q hq hqT]
    exact hx.2.2
  have hq' : q ∈ C.chart.source := T.mapsTo q hq hqT
  have htq : T.f (A.chart.extend I q) = C.chart.extend I q := T.agrees q hq hqT
  have hYq : Y (C.chart.extend I q) = entries b F C (C.chart.extend I q) :=
    he ⟨(C.chart.extend I).map_source (by rwa [C.chart.extend_source]), hr.1⟩
  simp only [Function.comp_apply, htq, hYq]
  exact (entries_change b F C A ha R T hq' hq hr.2 hqT).symm

end Curvature.Cap
