import Curvature.Geometry.Intrinsic
import Curvature.Measure.Coarea
import Curvature.Tensor.Bilinear

/-!
# Smooth tensor representatives of curvature jets

For `st:sequence:scaling`, the curvature and Ricci jet components in
each extended chart come from a single smooth open metric representative.
All arguments, including transverse arguments at a face, are retained.
-/

open Filter Module Set MeasureTheory
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature

namespace SmoothMetric

open Chart

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [FiniteDimensional ℝ E] {g : BilinearField I M}

/-- Tensor form of the ambient covariant curvature jet. -/
def jetTensor (hg : SmoothMetric I g) (k : ℕ) (x : M) : Tensor (TangentSpace I x) 0 (4+k) :=
  letI := tangent_finite I x
  (Tensor.covariantEquiv _ _).symm (hg.jet k x).toMultilinearMap

/-- Tensor form of the covariant Ricci jet. -/
def ricciJetTensor (hg : SmoothMetric I g) (k : ℕ) (x : M) : Tensor (TangentSpace I x) 0 (2+k) :=
  letI := tangent_finite I x
  (Tensor.covariantEquiv _ _).symm (hg.ricciJet k x).toMultilinearMap

variable [Fintype ι] [DecidableEq ι]

private theorem regular_of_jet {p : ℕ} (b : Basis ι ℝ E)
    (F : ∀ x : M, TangentSpace I x [×p]→L[ℝ] ℝ)
    (h : ∀ a x : M, x ∈ (extChartAt I a).source →
      ∃ (W : Set E) (R : E → E [×p]→L[ℝ] ℝ), IsOpen W ∧ extChartAt I a x ∈ W ∧
        ContDiffOn ℝ ∞ R W ∧ ∀ z ∈ (extChartAt I a).source, extChartAt I a z ∈ W →
          ∀ v, F z v = R (extChartAt I a z) (fun i => chartD I a z (v i))) :
    Coarea.RegularTensor I b ∞ (fun x =>
      letI := tangent_finite I x
      (Tensor.covariantEquiv _ _).symm (F x).toMultilinearMap) := by
  intro a y hy i j
  let χ := extChartAt I a
  obtain ⟨W,R,hW,hx,hR,he⟩ := h a (χ.symm y) (χ.map_target hy)
  rw [χ.right_inv hy] at hx
  let v : Fin p → E := fun k => b (j k)
  refine ⟨fun z => R z v,W,hW,hx,
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => E) ℝ v).contDiff.comp_contDiffOn hR,?_⟩
  intro z hz
  let x := χ.symm z
  have hx' : x ∈ χ.source := χ.map_target hz.1
  have hz' : extChartAt I a x = z := χ.right_inv hz.1
  have ht := he x hx' (hz'.symm ▸ hz.2)
    (fun k => (chartD I a x).inverse (v k))
  simp only [(chartD_invertible I hx').self_apply_inverse,hz'] at ht
  letI := tangent_finite I x
  unfold Coarea.tensorEntry
  dsimp only
  rw [← Tensor.covariant_apply, LinearEquiv.apply_symm_apply]
  exact ht.symm

theorem regular_jetTensor (hg : SmoothMetric I g) (ha : HasChartExtensions I I (id : M → M))
    (b : Basis ι ℝ E) (k : ℕ) : Coarea.RegularTensor I b ∞ (hg.jetTensor k) := by
  letI := FiniteDimensional.complete ℝ E
  refine regular_of_jet b (hg.jet k) fun a x hx => ?_
  obtain ⟨G,W,h⟩ := hg.local_extension x a hx
  exact ⟨W,curvatureJet G k,h.metric.isOpen,h.mem,h.metric.smooth_curvatureJet k,
    fun _ hz hw => hg.jet_on ha h k hz hw⟩

theorem regular_ricciJetTensor (hg : SmoothMetric I g) (ha : HasChartExtensions I I (id : M → M))
    (b : Basis ι ℝ E) (k : ℕ) : Coarea.RegularTensor I b ∞ (hg.ricciJetTensor k) := by
  letI := FiniteDimensional.complete ℝ E
  refine regular_of_jet b (hg.ricciJet k) fun a x hx => ?_
  obtain ⟨G,W,h⟩ := hg.local_extension x a hx
  refine ⟨W,covJet (christoffel G) (covTwo (E := E) ∘ ricci G) k,h.metric.isOpen,h.mem,
    contDiffOn_covJet h.metric.isOpen h.metric.smooth_christoffel
      ((covTwo (E := E)).contDiff.comp_contDiffOn h.metric.smooth_ricci) k,?_⟩
  intro z hz hw v
  rw [hg.ricciJet_eq ha (show MetricRepresentative I g a z G W from
    ⟨hz,hw,h.metric,h.agrees⟩)]
  rfl

end SmoothMetric
end Curvature
