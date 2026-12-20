import Curvature.Geometry.CapTransport.Overlap

/-!
# Ambient mixed covariant jets at every order

At a point choose one simultaneous extension in the preferred chart.
Every other representative gives this same tensor. This supplies
regularity of the new field on the entire manifold, so the construction
can be applied to all its slots at the next order.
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

def chosen (p : M) : Rep (preferred ha p) g b F p :=
  (exists_rep ha (preferred ha p) hg hF (mem_chart_source H p)).choose

def derivative : Ambient I M r (s + 1) := fun p => (chosen ha hg hF p).value ha

namespace Rep

variable (R : Rep A g b F p)

/-- The chosen representative can always be replaced by any other one. -/
theorem derivative_eq : derivative ha hg hF p = R.value ha :=
  (chosen ha hg hF p).value_eq R ha (A.fromCenter p R.source).some (A.toCenter p R.source).some

/-- All the local derivative entries agree on the full patch. -/
theorem derivative_agrees :
    EqOn (advance b R.metric R.tensor) (entries b (derivative ha hg hF) A)
      ((A.chart.extend I).target ∩ R.domain) := by
  intro x hx
  obtain ⟨q, hq, rfl⟩ := (A.chart.extend I).surjOn hx.1
  rw [A.chart.extend_source] at hq
  let T := R.recenter hq hx.2
  ext i j
  rw [entries_apply b _ A ha hq, T.derivative_eq ha hg hF, value,
    LinearEquiv.apply_symm_apply]
  rfl

/-- This operation uses the same metric and the same open extension
domain as at the preceding order. -/
def advanceRep : Rep A g b (derivative ha hg hF) p :=
  ⟨R.source, R.domain, R.mem, R.metric, advance b R.metric R.tensor, R.regular,
    R.smooth.advance R.regular b, R.metric_agrees, R.derivative_agrees ha hg hF⟩

end Rep

theorem regular_derivative : Coarea.RegularTensor I b ∞ (derivative ha hg hF) := by
  intro a x hx i j
  obtain ⟨p, hp, rfl⟩ := (extChartAt I a).surjOn hx
  rw [extChartAt_source] at hp
  obtain ⟨R, _⟩ := exists_rep ha (preferred ha a) hg hF hp
  let T := R.advanceRep ha hg hF
  exact ⟨fun y => T.tensor y i j, T.domain, T.regular.isOpen, T.mem, T.smooth i j,
    fun y hy => congrArg (fun X => X i j) (T.agrees hy)⟩

/-- Covariant derivatives with a proof of the ambient extension property
at each finite order. A previous derivative index is a lower index in
the next application. -/
def jets : (k : ℕ) → {Y : Ambient I M r (s + k) // Coarea.RegularTensor I b ∞ Y}
  | 0 => ⟨F, hF⟩
  | k + 1 => ⟨derivative ha hg (jets k).property, regular_derivative ha hg (jets k).property⟩

namespace Rep

variable (R : Rep A g b F p)

/-- Every finite derivative has a representative in the very same
coordinate domain. This is the induction through all lower slots. -/
theorem jets_agree (k : ℕ) :
    EqOn (iterate b R.metric R.tensor k) (entries b (jets ha hg hF k).val A)
      ((A.chart.extend I).target ∩ R.domain) := by
  induction k with
  | zero => exact R.agrees
  | succ k ih =>
    let T : Rep A g b (jets ha hg hF k).val p :=
      ⟨R.source, R.domain, R.mem, R.metric, iterate b R.metric R.tensor k, R.regular,
        R.smooth.iterate R.regular b k, R.metric_agrees, ih⟩
    exact T.derivative_agrees ha hg (jets ha hg hF k).property

theorem jet_components (k : ℕ) (i : Fin r → ι) (j : Fin (s + k) → ι) :
    iterate b R.metric R.tensor k (A.chart.extend I p) i j =
      components (A.basis ha R.source b) r (s + k) ((jets ha hg hF k).val p) (i, j) := by
  have hx : A.chart.extend I p ∈ (A.chart.extend I).target ∩ R.domain :=
    ⟨(A.chart.extend I).map_source (by rw [A.chart.extend_source]; exact R.source), R.mem⟩
  rw [R.jets_agree ha hg hF k hx, entries_apply b _ A ha R.source]

include ha hg hF in
/-- Independence of all extensions, including the coefficient extension
and the metric extension, at every finite order. -/
theorem jet_unique (T : Rep A g b F p) (k : ℕ) :
    iterate b R.metric R.tensor k (A.chart.extend I p) =
      iterate b T.metric T.tensor k (A.chart.extend I p) := by
  ext i j
  rw [R.jet_components ha hg hF, T.jet_components ha hg hF]

include hg hF in
/-- The transformation formula on any pair of charts about the same
point, without restricting any tangent direction to the face. -/
theorem jet_transition (T : Rep B g b F p) (k : ℕ) :
    iterate b T.metric T.tensor k (B.chart.extend I p) =
      Tensor.act (transition (A.basis ha R.source b) (B.basis ha T.source b))
        (transition (B.basis ha T.source b) (A.basis ha R.source b))
        (iterate b R.metric R.tensor k (A.chart.extend I p)) := by
  ext i j
  rw [T.jet_components ha hg hF, act_apply,
    components_transition (A.basis ha R.source b)]
  simp only [R.jet_components ha hg hF]

end Rep
end Curvature.Cap
