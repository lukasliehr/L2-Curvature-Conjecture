import Curvature.Geometry.MetricDefinitions.NormalFrame
import Curvature.Geometry.Connection
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Normal frames on the actual tangent bundle

Lemma 75.7 (`st:fm109-2:frames`), first assertion. Pull the local
coordinate normal frame back along the extended chart. Its derivative
is the covariant derivative of the actual section, computed by the same
local metric extension. This also applies at a face under the ambient
extension convention.
-/

open Filter Module Set IsManifold Bundle VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.IsRiemannian

variable {E M H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)

private theorem representative_apply {p : M} {U : Set E}
    (A : MetricRepresentative I g p p (hg.representative p) U) {q : M}
    (hq : q ∈ (extChartAt I p).source) (hu : extChartAt I p q ∈ U) (v w : E) :
    hg.representative p (extChartAt I p q) v w =
      g q ((chartD I p q).inverse v) ((chartD I p q).inverse w) := by
  rw [A.agrees ⟨(extChartAt I p).map_source hq, hu⟩, chartMetric_apply,
    (extChartAt I p).left_inv hq]

/-- At every point there is a smooth orthonormal frame on a neighbourhood
with all its covariant derivatives of order one zero at the centre. -/
theorem normal_frame (p : M) :
    ∃ (W : Set M) (X : Fin (finrank ℝ E) → ∀ q : M, TangentSpace I q),
      IsOpen W ∧ p ∈ W ∧ IsLocalFrameOn I E ∞ X W ∧
      (∀ q ∈ W, ∀ i j, g q (X i q) (X j q) = if i = j then 1 else 0) ∧
      ∀ i, hg.vectorDerivative (X i) p = 0 := by
  letI := FiniteDimensional.complete ℝ E
  let χ := extChartAt I p
  let G := hg.representative p
  obtain ⟨U, A⟩ := hg.representative_spec p
  have hpos (v : E) (hv : v ≠ 0) : 0 < G (χ p) v v := by
    rw [show G (χ p) v v = _ from hg.representative_apply A A.source A.mem v v]
    exact hg.positive _ _ ((map_ne_zero_iff _ (chartD_invertible I A.source).inverse.injective).mpr hv)
  obtain ⟨b, hb⟩ := exists_ortho_frame (B := (G (χ p)).toBilinForm)
    (A.metric.symm _ A.mem) hpos rfl
  obtain ⟨O, e, ho, hpO, hOU, he, hframe, hnormal⟩ := A.metric.normal_frame A.mem hb
  let W := (chartAt H p).source ∩ χ ⁻¹' O
  let X (i : Fin (finrank ℝ E)) (q : M) : TangentSpace I q :=
    (chartD I p q).inverse (e i (χ q))
  have hs {q : M} (hq : q ∈ W) : q ∈ χ.source := by
    rw [show χ = _ from rfl, extChartAt_source]
    exact hq.1
  have hc (q : M) (hq : q ∈ W) :
      ∃ c : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I q),
        (∀ i, c i = X i q) ∧ Observer.OrthoFrame (g q).toBilinForm c := by
    obtain ⟨c, hec, hb'⟩ := hframe (χ q) hq.2
    have hD := (chartD_invertible I (hs hq)).inverse
    let L := LinearEquiv.ofBijective (chartD I p q).inverse.toLinearMap
      ⟨hD.injective, hD.surjective⟩
    refine ⟨c.map L, fun i => by rw [Basis.map_apply, hec]; rfl, ?_⟩
    intro i j
    exact (hg.representative_apply A (hs hq) (hOU hq.2) (c i) (c j)).symm.trans (hb' i j)
  refine ⟨W, X, isOpen_extChartAt_preimage p ho, ⟨mem_chart_source H p, hpO⟩,
    ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro q hq
    obtain ⟨c, hc', _⟩ := hc q hq
    rw [← funext hc']
    exact c.linearIndependent
  · intro q hq
    obtain ⟨c, hc', _⟩ := hc q hq
    rw [← funext hc']
    exact c.span_eq.ge
  · intro i q hq
    have hχ : ContMDiffAt I 𝓘(ℝ, E) ∞ χ q :=
      contMDiffOn_extChartAt.contMDiffAt ((chartAt H p).open_source.mem_nhds hq.1)
    have hV : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun y => (⟨y, e i y⟩ : TangentBundle 𝓘(ℝ, E) E)) (χ q) :=
      contMDiffAt_vectorSpace_iff_contDiffAt.mpr ((he i).1.contDiffAt (ho.mem_nhds hq.2))
    exact (hV.mpullback_vectorField_preimage hχ (chartD_invertible I (hs hq))
      (by simp)).contMDiffWithinAt
  · intro q hq i j
    obtain ⟨c, hc', h⟩ := hc q hq
    rw [← hc', ← hc']
    exact h i j
  · intro i
    have hx : VectorRepresentative I (X i) p p (e i) O := by
      refine ⟨ho, hpO, (he i).1, ?_⟩
      intro y hy
      obtain ⟨q, hq, rfl⟩ := χ.surjOn hy.1
      rw [vectorEntry_apply hq]
      exact ((chartD_invertible I hq).self_apply_inverse _).symm
    ext u
    rw [SmoothMetric.vectorDerivative, hx.vectorDerivativeInChart_apply A.source, hnormal,
      map_zero, zero_apply]

end Curvature.IsRiemannian
