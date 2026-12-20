import Curvature.Geometry.CapTransport.Change

/-!
# Smooth boundary charts in the ambient-extension convention

A chart in the maximal atlas about a face has two-sided local smooth
extensions of the transitions to the preferred atlas, as in C1. These
are hypotheses on coordinate maps, never on a tensor or its derivatives.
The definition specializes to the preferred charts by
`HasChartExtensions I I id`. It applies to the actual Euclidean
half-space models as well as boundaryless models.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Cap

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {a c : OpenPartialHomeomorph M H} {p q : M}

/-- A smooth local extension of one change of chart. -/
structure Change (I : ModelWithCorners ℝ E H) (a c : OpenPartialHomeomorph M H) (p : M) where
  domain : Set E
  f : E → E
  open_domain : IsOpen domain
  mem : (a.extend I) p ∈ domain
  smooth : ContDiffOn ℝ ∞ f domain
  mapsTo : ∀ q ∈ a.source, (a.extend I) q ∈ domain → q ∈ c.source
  agrees : ∀ q ∈ a.source, (a.extend I) q ∈ domain → f (a.extend I q) = c.extend I q

/-- Smooth charts in the sense of C1. We need the transitions to and
from the chart centred at each point of the source. -/
structure SmoothChart (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] where
  chart : OpenPartialHomeomorph M H
  member : chart ∈ maximalAtlas I ∞ M
  fromCenter : ∀ p ∈ chart.source, Nonempty (Change I (chartAt H p) chart p)
  toCenter : ∀ p ∈ chart.source, Nonempty (Change I chart (chartAt H p) p)

def preferredChange {a c : M} {f : E → E} {W : Set E}
    (R : ChartRepresentative I I id a c p f W) :
    Change I (chartAt H a) (chartAt H c) p where
  domain := W
  f := f
  open_domain := R.isOpen
  mem := R.mem
  smooth := R.smooth
  mapsTo q hq hw := by
    rw [← extChartAt_source I]
    exact R.mapsTo q (by rwa [extChartAt_source]) hw
  agrees q hq hw := R.agrees q (by rwa [extChartAt_source]) hw

variable [IsManifold I ∞ M]

def preferred (h : HasChartExtensions I I (id : M → M)) (a : M) : SmoothChart I M where
  chart := chartAt H a
  member := chart_mem_maximalAtlas a
  fromCenter p hp := by
    obtain ⟨_, _, R⟩ := h p p a (mem_extChartAt_source p)
      (by change p ∈ (extChartAt I a).source; rwa [extChartAt_source])
    exact ⟨preferredChange R⟩
  toCenter p hp := by
    obtain ⟨_, _, R⟩ := h p a p (by rwa [extChartAt_source])
      (mem_extChartAt_source p)
    exact ⟨preferredChange R⟩

namespace SmoothChart

variable (A B : SmoothChart I M)

/-- Ambient differential, including the direction transverse to the face. -/
def D (A : SmoothChart I M) (p : M) : TangentSpace I p →L[ℝ] E :=
  mfderiv I 𝓘(ℝ, E) (A.chart.extend I) p

omit [IsManifold I ∞ M] in
theorem differentiable (hp : p ∈ A.chart.source) :
    MDifferentiableAt I 𝓘(ℝ, E) (A.chart.extend I) p :=
  ((OpenPartialHomeomorph.contMDiffOn_extend A.member).contMDiffAt
    (A.chart.open_source.mem_nhds hp)).mdifferentiableAt (by simp)

omit [IsManifold I ∞ M] in
theorem unique : UniqueDiffOn ℝ (A.chart.extend I).target := by
  rw [A.chart.extend_target]
  exact I.uniqueDiffOn_preimage A.chart.open_target

omit [IsManifold I ∞ M] in
theorem continuousAt (hp : p ∈ A.chart.source) : ContinuousAt (A.chart.extend I) p :=
  (A.differentiable hp).continuousAt

omit [IsManifold I ∞ M] in
theorem derivative (R : Change I A.chart B.chart p) (hq : q ∈ A.chart.source)
    (hu : A.chart.extend I q ∈ R.domain) (u : TangentSpace I q) :
    fderiv ℝ R.f (A.chart.extend I q) (A.D q u) = B.D q u := by
  have he : R.f ∘ A.chart.extend I =ᶠ[𝓝 q] B.chart.extend I := by
    filter_upwards [A.chart.open_source.mem_nhds hq,
      (A.continuousAt hq).preimage_mem_nhds (R.open_domain.mem_nhds hu)] with z hz hw
    exact R.agrees z hz hw
  have hd := ((R.smooth.contDiffAt (R.open_domain.mem_nhds hu)).differentiableAt
    (by simp)).mdifferentiableAt
  have h := he.mfderiv_eq (I := I) (I' := 𝓘(ℝ, E))
  rw [mfderiv_comp _ hd (A.differentiable hq), mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h u

variable [FiniteDimensional ℝ E]

theorem invertible (hatlas : HasChartExtensions I I (id : M → M))
    (hp : p ∈ A.chart.source) : (A.D p).IsInvertible := by
  let C := preferred hatlas p
  let P := (A.fromCenter p hp).some
  let Q := (A.toCenter p hp).some
  have hc : p ∈ C.chart.source := mem_chart_source H p
  have hC : (C.D p).IsInvertible := chartD_invertible I (mem_extChartAt_source p)
  let L := fderiv ℝ P.f (C.chart.extend I p)
  have he (u : E) : fderiv ℝ Q.f (A.chart.extend I p) (L u) = u := by
    obtain ⟨w, rfl⟩ := hC.surjective u
    unfold L
    rw [C.derivative A P hc P.mem, A.derivative C Q hp Q.mem]
  have hi : L.IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap (Function.LeftInverse.injective he)
      ).toContinuousLinearEquiv, rfl⟩
  have h : L.comp (C.D p) = A.D p := ContinuousLinearMap.ext (C.derivative A P hc P.mem)
  rw [← h]
  exact hi.comp hC

variable (ha : HasChartExtensions I I (id : M → M)) [Fintype ι] [DecidableEq ι]

/-- The basis of the whole tangent space given by the chart. -/
def basis (hp : p ∈ A.chart.source) (b : Basis ι ℝ E) : Basis ι ℝ (TangentSpace I p) :=
  b.map (A.invertible ha hp).choose.symm.toLinearEquiv

omit [Fintype ι] [DecidableEq ι] in
theorem D_basis (hp : p ∈ A.chart.source) (b : Basis ι ℝ E) (i : ι) :
    A.D p (A.basis ha hp b i) = b i := by
  let L := (A.invertible ha hp).choose
  exact (DFunLike.congr_fun (A.invertible ha hp).choose_spec.symm _).trans
    (L.apply_symm_apply _)

omit [Fintype ι] [DecidableEq ι] in
theorem basis_apply (hp : p ∈ A.chart.source) (b : Basis ι ℝ E) (i : ι) :
    A.basis ha hp b i = (A.D p).inverse (b i) := by
  apply (A.invertible ha hp).injective
  rw [D_basis, (A.invertible ha hp).self_apply_inverse]

theorem dual_apply (hp : p ∈ A.chart.source) (b : Basis ι ℝ E) (i : ι) :
    (A.basis ha hp b).dualBasis i = (b.dualBasis i).comp (A.D p).toLinearMap := by
  apply (A.basis ha hp b).ext
  intro j
  change _ = b.dualBasis i (A.D p (A.basis ha hp b j))
  rw [Basis.dualBasis_apply_self, D_basis, Basis.dualBasis_apply_self]

theorem transition_eq (R : Change I A.chart B.chart p) (b : Basis ι ℝ E)
    (hq : q ∈ A.chart.source) (hq' : q ∈ B.chart.source)
    (hu : A.chart.extend I q ∈ R.domain) :
    Tensor.frameMatrix b (fderiv ℝ R.f (A.chart.extend I q)) =
      Tensor.transition (A.basis ha hq b) (B.basis ha hq' b) := by
  ext i j
  rw [Tensor.frameMatrix_apply, Tensor.transition_apply, B.dual_apply]
  change _ = b.dualBasis i (B.D q (A.basis ha hq b j))
  rw [← A.derivative B R hq hu, A.D_basis]

end SmoothChart
end Curvature.Cap
