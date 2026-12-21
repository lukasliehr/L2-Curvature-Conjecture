import Curvature.Connection.Setting.Level
import Curvature.Connection.Setting.Scalar
import Curvature.Measure.Coarea.FoliationChart.Linear

/-!
# The clock as a coordinate of the open extension

For `st:connection:setting`. At an interior point one can keep the
source of the new chart inside the original chart target. At a face
we straighten the extended clock, without requiring the original side
to be a time half-space in the new coordinates.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

open Chart
open Harmonic (X)

namespace Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

include C in
theorem lorentzian_extension {p a : M} (hp : p ∈ (extChartAt I a).source) :
    ∃ (G : E → Form E) (U : Set E), MetricRepresentative I g a p G U ∧
      ∀ y ∈ U, ∃ b : Basis (Fin 4) ℝ E, Observer.LorentzFrame (G y).toBilinForm b 0 := by
  obtain ⟨U,G,A,hG⟩ := exists_metricRepresentative I hp C.metric.symm
    (C.metric.nondegenerate p) (C.metric.entries p a hp)
  refine ⟨G,U,A,fun y hy => ?_⟩
  obtain ⟨P,hP⟩ := hG y hy
  obtain ⟨D,hD⟩ := chartD_invertible I hp
  let L := D.toLinearEquiv.trans P.symm
  have ht (i : Fin 4) : P (L (C.frame p i)) = chartD I a p (C.frame p i) :=
    (P.apply_symm_apply _).trans (DFunLike.congr_fun hD (C.frame p i))
  refine ⟨(C.frame p).map L,fun i k => ?_⟩
  rw [ContinuousLinearMap.toBilinForm_apply, Basis.map_apply, Basis.map_apply,
    hP, ht, ht, chartMetric_map I g hp]
  exact C.orthonormal p i k

include C in
theorem clock_chart {p a : M} (hp : p ∈ (extChartAt I a).source)
    {O : Set E} (ho : IsOpen O) (hm : extChartAt I a p ∈ O) :
    ∃ (G : E → Form E) (u : E → ℝ) (ψ : OpenPartialHomeomorph E (ℝ × X)),
      ψ.source ⊆ O ∧ MetricRepresentative I g a p G ψ.source ∧
      ScalarRepresentative I t a p u ψ.source ∧
      (∀ y ∈ ψ.source, ∃ b : Basis (Fin 4) ℝ E, Observer.LorentzFrame (G y).toBilinForm b 0) ∧
      (∀ y ∈ ψ.source, G y (scalarGradient G u y) (scalarGradient G u y) < 0) ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      (∀ y, (ψ y).1 = u y) ∧
      (∀ q ∈ (extChartAt I a).source, extChartAt I a q ∈ ψ.source →
        (ψ (extChartAt I a q)).1 = t q) := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨G,U,A,hG⟩ := C.lorentzian_extension hp
  obtain ⟨u,V,B⟩ := C.clock p a hp
  let T := scalarGradient G u
  let r (y : E) := G y (T y) (T y)
  let W := (U ∩ V) ∩ O
  let Ω := W ∩ r ⁻¹' Iio 0
  have F := Coarea.gradient_representative C.metric.toSmoothMetric A B
  have hW : IsOpen W := (A.metric.isOpen.inter B.isOpen).inter ho
  have hs : ContDiffOn ℝ ∞ r W :=
    ((A.metric.smooth.mono (fun _ hy => hy.1.1)).clm_apply
      (F.smooth.mono inter_subset_left)).clm_apply (F.smooth.mono inter_subset_left)
  have hΩ : IsOpen Ω := hs.continuousOn.isOpen_inter_preimage hW isOpen_Iio
  have hx : extChartAt I a p ∈ Ω := by
    refine ⟨⟨F.mem,hm⟩,?_⟩
    change G _ (scalarGradient G u _) (scalarGradient G u _) < 0
    rw [F.eval hp F.mem, A.eval hp A.mem]
    exact C.timelike p
  have hd : Function.Surjective (fderiv ℝ u (extChartAt I a p)) := by
    have H := C.metric.normalVelocity_clock (C.timelike p)
    rw [B.deriv hp B.mem, ContinuousLinearMap.comp_apply] at H
    intro z
    exact ⟨z • chartD I a p (normalVelocity I g t p),by rw [map_smul,H,smul_eq_mul,mul_one]⟩
  let b : E ≃L[ℝ] ℝ × X := ContinuousLinearEquiv.ofFinrankEq
    (by simp [C.dim,finrank_prod,Harmonic.X])
  obtain ⟨φ,hφ,hsub,h₁,h₂,he⟩ := Coarea.local_coordinates b hΩ hx
    (B.smooth.mono fun _ hy => hy.1.1.2) hd
  let ψ := φ.trans b.toHomeomorph.toOpenPartialHomeomorph
  have hU : ψ.source ⊆ U := fun _ hy => (hsub hy.1).1.1.1
  have hV : ψ.source ⊆ V := fun _ hy => (hsub hy.1).1.1.2
  have hp' : extChartAt I a p ∈ ψ.source := ⟨hφ,trivial⟩
  refine ⟨G,u,ψ,fun _ hy => (hsub hy.1).1.2,⟨hp,hp',A.metric.mono ψ.open_source hU,
    fun _ hy => A.agrees ⟨hy.1,hU hy.2⟩⟩,⟨ψ.open_source,hp',B.smooth.mono hV,
    fun z hz hy => B.agrees z hz (hV hy)⟩,fun y hy => hG y (hU hy),
    fun _ hy => (hsub hy.1).2,b.contDiff.comp_contDiffOn (h₁.mono fun _ hy => hy.1),
    h₂.comp b.symm.contDiff.contDiffOn (fun _ hy => hy.2),he,?_⟩
  exact fun q hq hu => (he _).trans (B.agrees _ hq (hV hu))

include C in
theorem interior_level (p : M) (hi : I.IsInteriorPoint p) :
    ∃ ψ : OpenPartialHomeomorph E (ℝ × X), extChartAt I p p ∈ ψ.source ∧
      ψ.source ⊆ (extChartAt I p).target ∧ ContDiffOn ℝ ∞ ψ ψ.source ∧
      ContDiffOn ℝ ∞ ψ.symm ψ.target ∧ ∀ y ∈ ψ.source,
        t ((extChartAt I p).symm y) = t p ↔ (ψ y).1 = t p := by
  obtain ⟨_,_,ψ,hs,A,_,_,_,hψ,hψ',_,he⟩ := C.clock_chart (mem_extChartAt_source p)
    isOpen_interior (I.isInteriorPoint_iff.mp hi)
  refine ⟨ψ,A.mem,hs.trans interior_subset,hψ,hψ',fun y hy => ?_⟩
  obtain ⟨q,hq,rfl⟩ := (extChartAt I p).surjOn (interior_subset (hs hy))
  rw [(extChartAt I p).left_inv hq, he _ hq hy]

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Level I J t s j)

include C L in
theorem positive_extension {p a : N} (hp : p ∈ (extChartAt J a).source) :
    ∃ (h : X → Form X) (U : Set X), MetricRepresentative J (inducedField J I j g) a p h U ∧
      ∀ y ∈ U, ∀ v, v ≠ 0 → 0 < h y v v := by
  let P := C.spatial L
  obtain ⟨U,h,A,h'⟩ := exists_metricRepresentative J hp P.symm
    (P.nondegenerate p) (P.entries p a hp)
  refine ⟨h,U,A,fun y hy v hv => ?_⟩
  obtain ⟨Q,hQ⟩ := h' y hy
  rw [hQ, chartMetric_apply, (extChartAt J a).left_inv hp]
  exact P.positive p _ ((map_ne_zero_iff _ (chartD_invertible J hp).inverse.injective).mpr
    ((map_ne_zero_iff Q Q.injective).mpr hv))

end Setting
end Curvature.Connection
