import Curvature.Geometry.Ambient
import Curvature.Geometry.Riemannian
import Curvature.Geometry.MetricDefinitions.Pairing

/-!
# Metrics, duality and time orientation

Definition 10.13(1)–(3) (`st:geometry:metric-def`). The metric is a field
on the tangent spaces. Each lowering equivalence is constructed from that
field. For a boundaryless model the smooth coordinate definition agrees
with the smooth Riemannian metric bundle.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth, positive definite metric on every tangent space. -/
structure IsRiemannian (g : BilinearField I M) : Prop extends SmoothMetric I g where
  positive : ∀ p v, v ≠ 0 → 0 < g p v v

/-- Lorentz signature with the first basis vector timelike. -/
structure IsLorentzian (g : BilinearField I M) : Prop extends SmoothMetric I g where
  dim : 2 ≤ finrank ℝ E
  frame : ∀ p, ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I p),
    Observer.LorentzFrame (g p).toBilinForm b ⟨0, by omega⟩

variable {I} {g : BilinearField I M} {p : M}

def Timelike (g : BilinearField I M) {p : M} (X : TangentSpace I p) : Prop := g p X X < 0

def NullVector (g : BilinearField I M) {p : M} (X : TangentSpace I p) : Prop :=
  X ≠ 0 ∧ g p X X = 0

def SameTimeOrientation (g : BilinearField I M) {p : M} (X Y : TangentSpace I p) : Prop :=
  Timelike g X ∧ Timelike g Y ∧ g p X Y < 0

/-- Signed orthonormality for a metric of any nondegenerate signature. -/
def IsMetricFrame {ι : Type*} [DecidableEq ι] (g : BilinearField I M) {p : M}
    (b : Basis ι ℝ (TangentSpace I p)) : Prop :=
  ∃ w : ι → ℝ, (∀ i, w i * w i = 1) ∧
    ∀ i j, g p (b i) (b j) = if i = j then w i else 0

theorem SmoothMetric.fibre_nondegenerate (hg : SmoothMetric I g) (p : M) :
    (g p).toBilinForm.Nondegenerate := by
  have h (u : TangentSpace I p) (hu : ∀ v, g p u v = 0) : u = 0 := by
    apply hg.nondegenerate p
    ext v
    rw [hu, map_zero, zero_apply]
  exact ⟨h, fun v hv => h v fun u => (hg.symm p v u).trans (hv u)⟩

variable [IsManifold I 1 M]

theorem tangent_finite (I : ModelWithCorners ℝ E H) [IsManifold I 1 M] (p : M) :
    FiniteDimensional ℝ (TangentSpace I p) := by
  obtain ⟨e, _⟩ := chartD_invertible I (mem_extChartAt_source p)
  exact e.symm.toLinearEquiv.finiteDimensional

omit [FiniteDimensional ℝ E] in
theorem tangent_finrank (p : M) : finrank ℝ (TangentSpace I p) = finrank ℝ E := by
  obtain ⟨e, _⟩ := chartD_invertible I (mem_extChartAt_source p)
  exact e.toLinearEquiv.finrank_eq

/-- Lower a vector by the actual bilinear field. -/
def SmoothMetric.flat (hg : SmoothMetric I g) (p : M) :
    TangentSpace I p ≃ₗ[ℝ] Dual ℝ (TangentSpace I p) := by
  letI := tangent_finite I p
  exact (g p).toBilinForm.toDual (hg.fibre_nondegenerate p)

theorem SmoothMetric.flat_apply (hg : SmoothMetric I g) (X Y : TangentSpace I p) :
    hg.flat p X Y = g p X Y := rfl

theorem SmoothMetric.sharp_apply (hg : SmoothMetric I g) (α : Dual ℝ (TangentSpace I p))
    (Y : TangentSpace I p) : g p ((hg.flat p).symm α) Y = α Y := by
  rw [← hg.flat_apply, LinearEquiv.apply_symm_apply]

theorem SmoothMetric.exists_metric_frame (hg : SmoothMetric I g) (p : M) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I p), IsMetricFrame g b := by
  letI := tangent_finite I p
  exact exists_signed_frame (B := (g p).toBilinForm) (hg.symm p) (hg.fibre_nondegenerate p)
    (tangent_finrank p)

theorem IsRiemannian.exists_ortho (hg : IsRiemannian I g) (p : M) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I p),
      Observer.OrthoFrame (g p).toBilinForm b := by
  letI := tangent_finite I p
  exact exists_ortho_frame (B := (g p).toBilinForm) (hg.symm p) (hg.positive p) (tangent_finrank p)

/-- The fibre norm on the whole tensor product including the scalar case. -/
def IsRiemannian.tensorNorm (hg : IsRiemannian I g) {r s : ℕ}
    (F : Tensor (TangentSpace I p) r s) : ℝ := Tensor.metricNorm (hg.flat p) F

theorem IsRiemannian.tensorPair_positive (hg : IsRiemannian I g) {r s : ℕ}
    {F : Tensor (TangentSpace I p) r s} (hF : F ≠ 0) :
    0 < Tensor.metricPair (hg.flat p) r s F F := by
  obtain ⟨b, hb⟩ := hg.exists_ortho p
  exact Tensor.metricPair_positive (L := hg.flat p) (b := b) (fun i j => hb i j) hF

end General

section Identity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {g : BilinearField 𝓘(ℝ, E) M}

theorem chartMetric_eq_coefficients (g : BilinearField 𝓘(ℝ, E) M) (a : M) :
    EqOn (chartMetric 𝓘(ℝ, E) g a) (Atlas.coefficients (chartAt E a) g) (chartAt E a).target := by
  intro y hy
  obtain ⟨p, hp, rfl⟩ := (chartAt E a).surjOn hy
  have hχ := chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) a
  let e := Atlas.differential hχ hp
  have h (w : E) : chartD 𝓘(ℝ, E) a p (e.symm w) = w := e.apply_symm_apply w
  ext u v
  rw [Atlas.coefficients_apply hχ hp]
  exact (congrArg₂ (chartMetric 𝓘(ℝ, E) g a (chartAt E a p) · ·) (h u).symm (h v).symm).trans
    (chartMetric_map 𝓘(ℝ, E) g (a := a) (p := p) (by rwa [extChartAt_source]) _ _)

theorem smoothMetric_iff_entries :
    SmoothMetric 𝓘(ℝ, E) g ↔
      (∀ p u v, g p u v = g p v u) ∧ (∀ p, Function.Injective (g p)) ∧
      Atlas.SmoothEntries (finBasis ℝ E) g := by
  constructor
  · intro hg
    refine ⟨hg.symm, hg.nondegenerate, (Atlas.smoothEntries_iff_preferred _).mpr ?_⟩
    intro p
    obtain ⟨G, U, hG⟩ := hg.local_extension p p (mem_extChartAt_source p)
    apply (hG.metric.smooth.contDiffAt (hG.metric.isOpen.mem_nhds hG.mem)).congr_of_eventuallyEq
    filter_upwards [hG.metric.isOpen.mem_nhds hG.mem,
      (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) p).mem_nhds (mem_extChartAt_target p)] with y hy ht
    have ht' : y ∈ (chartAt E p).target := by
      rw [extChartAt_target] at ht
      exact ht.1
    exact (chartMetric_eq_coefficients g p ht').symm.trans (hG.agrees ⟨ht, hy⟩).symm
  · rintro ⟨hs, hn, he⟩
    refine ⟨hs, hn, fun p a hp i j => ?_⟩
    rw [extChartAt_source] at hp
    refine ⟨(chartAt E a).target, _, (chartAt E a).open_target, (chartAt E a).map_source hp,
      he _ (chart_mem_maximalAtlas a) i j, ?_⟩
    intro y hy
    exact congrArg (fun L : Chart.Form E => L (finBasis ℝ E i) (finBasis ℝ E j))
      (chartMetric_eq_coefficients g a hy.2).symm

/-- On a boundaryless manifold this convention gives exactly a smooth
Riemannian metric in mathlib, with the original metric as its inner product. -/
theorem isRiemannian_iff_bundle :
    IsRiemannian 𝓘(ℝ, E) g ↔ ∃ G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
      (fun p : M => TangentSpace 𝓘(ℝ, E) p), G.inner = g := by
  constructor
  · intro h
    exact (Atlas.smoothEntries_iff_riemannianMetric _ h.symm h.positive).mp
      (smoothMetric_iff_entries.mp h.toSmoothMetric).2.2
  · rintro ⟨G, rfl⟩
    have hn (p : M) : Function.Injective (G.inner p) := by
      intro u v huv
      by_contra h
      have hh := G.pos p (u - v) (sub_ne_zero.mpr h)
      rw [map_sub (G.inner p), huv, sub_self, zero_apply] at hh
      exact lt_irrefl _ hh
    exact ⟨smoothMetric_iff_entries.mpr
      ⟨G.symm, hn, (Atlas.smoothSection_iff _).mp G.contMDiff⟩, G.pos⟩

end Identity

end Curvature
