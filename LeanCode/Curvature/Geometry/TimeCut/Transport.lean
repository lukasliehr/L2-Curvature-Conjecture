import Curvature.Geometry.TimeCut.Composition
import Curvature.Geometry.TimeCut.Leaf

/-!
# Smooth clocks and vacuum on a restriction

Composing scalar representatives gives smooth extensions at the new
time faces. The Ricci jet transport theorem applies there because the
cut inclusion has chart extensions and preserves the metric.

See `st:finite-P1:cauchy-restriction`, `st:main:development`.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H K M N : Type*} [TopologicalSpace H] [TopologicalSpace K]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {f : M → N} {t : N → ℝ}

theorem ScalarRepresentative.comp {p a : M} {b : N} {φ : E → F} {τ : F → ℝ}
    {U : Set E} {V : Set F} (B : ScalarRepresentative J t b (f p) τ V)
    (D : ChartRepresentative I J f a b p φ U) (ha : p ∈ (extChartAt I a).source) :
    ScalarRepresentative I (t ∘ f) a p (τ ∘ φ) (U ∩ φ ⁻¹' V) := by
  refine ⟨D.smooth.continuousOn.isOpen_inter_preimage D.isOpen B.isOpen,
    ⟨D.mem,?_⟩,B.smooth.comp (D.smooth.mono inter_subset_left) inter_subset_right,?_⟩
  · rw [mem_preimage,D.agrees p ha D.mem]
    exact B.mem
  · intro x hx hu
    have hm : extChartAt J b (f x) ∈ V := by rw [← D.agrees x hx hu.1]; exact hu.2
    rw [Function.comp_apply,D.agrees x hx hu.1,B.agrees _ (D.mapsTo x hx hu.1) hm]
    rfl

theorem SmoothScalar.comp (hg : SmoothScalar J t) (hf : HasChartExtensions I J f) :
    SmoothScalar I (t ∘ f) := by
  intro p a hp
  have hb := mem_extChartAt_source (I := J) (f p)
  obtain ⟨φ,U,D⟩ := hf p a (f p) hp hb
  obtain ⟨τ,V,B⟩ := hg (f p) (f p) hb
  exact ⟨_,_,B.comp D hp⟩

namespace TimeCut.Structure
variable {A : Time.Domain} {u : M → ℝ} (C : Structure I u A)
local notation "R" => (𝓡∂ 4)

theorem smooth_clock (ht : SmoothScalar I u) :
    letI := C.charts
    SmoothScalar R (restricted u A) :=
  letI := C.charts
  ht.comp C.extensions

theorem vacuum [FiniteDimensional ℝ E] [IsManifold I 1 M]
    {g : BilinearField I M} (hg : IsLorentzian I g) (hv : hg.VacuumOn univ) :
    letI := C.charts
    letI := C.manifold
    (C.metric_smooth hg).VacuumOn univ := by
  letI := C.charts
  letI := C.manifold
  intro p _
  have hd : finrank ℝ Model = finrank ℝ E := by
    obtain ⟨L,_⟩ := C.invertible p
    rw [← tangent_finrank (I := I) p.val,← tangent_finrank (I := R) p]
    exact L.toLinearEquiv.finrank_eq
  ext v
  rw [(C.metric_smooth hg).ricciJet_map hg.toSmoothMetric (C.smooth.mdifferentiable (by simp))
    C.extensions hd (C.metric_apply g),hv _ (mem_univ _)]
  rfl

end TimeCut.Structure
end Curvature
