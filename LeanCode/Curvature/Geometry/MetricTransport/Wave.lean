import Curvature.Geometry.MetricTransport.Connection

/-!
# Trace of the Hessian and the wave operator

For an indefinite metric take the trace of the covariant derivative
of the raised differential. The coordinate formula identifies this with
the metric contraction of the Hessian. Neither signature nor global
invertibility of the coordinate map enters the transformation law.

See `st:fd029-1:transport`.
-/

open Filter Module Set Manifold Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature

open Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]

variable {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {g : BilinearField I M} {h : BilinearField J N} {Φ : M → N} {U : Set M} {p : M}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
private theorem trace_intertwine {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {L : V →ₗ[ℝ] W} (hL : Function.Bijective L)
    (A : V →ₗ[ℝ] V) (B : W →ₗ[ℝ] W) (he : ∀ u, L (A u) = B (L u)) :
    LinearMap.trace ℝ V A = LinearMap.trace ℝ W B := by
  let e := LinearEquiv.ofBijective L hL
  have hc : e.conj A = B := by
    ext v
    rw [LinearEquiv.conj_apply_apply]
    exact (he (e.symm v)).trans (congrArg B (e.apply_symm_apply v))
  exact (LinearMap.trace_conj' A e).symm.trans (congrArg (LinearMap.trace ℝ W) hc)

namespace SmoothMetric

variable (hg : SmoothMetric I g) {f : M → ℝ}

def wave (f : M → ℝ) : M → ℝ := Current.divergence hg (gradient I g f)

include hg

theorem gradient_germ (ho : IsOpen U) (hp : p ∈ U) (hi : I.IsInteriorPoint p)
    (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U) :
    let α := extChartAt I p
    ∃ D : Set E, α p ∈ D ∧ IsMetricOn (hg.representative p) D ∧
      ContDiffOn ℝ ∞ (f ∘ α.symm) D ∧ vectorEntry I p (gradient I g f) =ᶠ[𝓝 (α p)]
        scalarGradient (hg.representative p) (f ∘ α.symm) := by
  intro α
  obtain ⟨A,hA⟩ := hg.representative_spec p
  let D := (interior α.target ∩ α.symm ⁻¹' U) ∩ A
  have hc : ContMDiffOn 𝓘(ℝ,E) I ∞ α.symm α.target := contMDiffOn_extChartAt_symm _
  have hD : IsOpen D := ((hc.continuousOn.mono interior_subset).isOpen_inter_preimage
    isOpen_interior ho).inter hA.metric.isOpen
  have hx : α p ∈ D := ⟨⟨I.isInteriorPoint_iff.mp hi,by rwa [mem_preimage,α.left_inv hA.source]⟩,
    hA.mem⟩
  have hs : ContDiffOn ℝ ∞ (f ∘ α.symm) D := contMDiffOn_iff_contDiffOn.mp
    (hf.comp (hc.mono fun _ hy => interior_subset hy.1.1) fun _ hy => hy.1.2)
  refine ⟨D,hx,hA.metric.mono hD inter_subset_right,hs,?_⟩
  filter_upwards [hD.eventually_mem hx] with y hy
  obtain ⟨z,hz,rfl⟩ := α.surjOn (interior_subset hy.1.1)
  have hzU : z ∈ U := by
    have H : α.symm (α z) ∈ U := hy.1.2
    rwa [α.left_inv hz] at H
  have he : mvfderiv I f z = (fderiv ℝ (f ∘ α.symm) (α z)).comp (chartD I p z) := by
    ext u
    have H := Current.scalar_entry_deriv_at
      ((hf.contMDiffAt (ho.mem_nhds hzU)).mdifferentiableAt (by simp)) hz u
    rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hy.1.1)] at H
    exact H.symm
  rw [vectorEntry_apply hz,gradient,he]
  exact hg.inverse_map
    (show MetricRepresentative I g p z (hg.representative p) A from
      ⟨hz,hy.2,hA.metric,hA.agrees⟩) _

theorem gradient_entry_diff (ho : IsOpen U) (hp : p ∈ U) (hi : I.IsInteriorPoint p)
    (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U) :
    DifferentiableAt ℝ (vectorEntry I p (gradient I g f)) (extChartAt I p p) := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨D,hx,hD,hs,he⟩ := hg.gradient_germ ho hp hi hf
  exact (((hD.smooth_scalarGradient hs).contDiffAt (hD.isOpen.mem_nhds hx)).differentiableAt
    (by simp)).congr_of_eventuallyEq he

theorem wave_chart (ho : IsOpen U) (hp : p ∈ U) (hi : I.IsInteriorPoint p)
    (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U) :
    hg.wave f p = scalarLaplace (hg.representative p) (f ∘ (extChartAt I p).symm)
      (extChartAt I p p) := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨D,hx,hD,hs,he⟩ := hg.gradient_germ ho hp hi hf
  let α := extChartAt I p
  let L := chartD I p p
  have hL : Function.Bijective L.toLinearMap := by
    have H := chartD_invertible I (mem_extChartAt_source p)
    exact ⟨H.injective,H.surjective⟩
  let A := hg.vectorDerivative (gradient I g f) p
  let B := ((hg.representative p (α p)).inverse).comp
    (scalarHessian (hg.representative p) (f ∘ α.symm) (α p))
  apply trace_intertwine hL A.toLinearMap B.toLinearMap
  intro u
  change chartD I p p (hg.vectorDerivative (gradient I g f) p u) = B (L u)
  rw [Current.tangent_derivative_apply, fderivWithin_of_mem_nhds
    (mem_interior_iff_mem_nhds.mp (I.isInteriorPoint_iff.mp hi)),he.fderiv_eq (𝕜 := ℝ),
    ← vectorEntry_apply (mem_extChartAt_source p),he.eq_of_nhds]
  exact hD.scalarGradient_deriv hs hx _

end SmoothMetric

namespace MetricTransport

variable [FiniteDimensional ℝ F] [IsManifold J ∞ N]
    (P : MetricTransport I J g h Φ U) (hg : SmoothMetric I g) (hh : SmoothMetric J h)

include P

theorem wave (hp : p ∈ U) (hi : I.IsInteriorPoint p) {f : N → ℝ} {D : Set N}
    (ho : IsOpen D) (hq : Φ p ∈ D) (hf : ContMDiffOn J 𝓘(ℝ,ℝ) ∞ f D) :
    hg.wave (f ∘ Φ) p = hh.wave f (Φ p) := by
  let W := U ∩ Φ ⁻¹' D
  have hw : IsOpen W := P.smooth.continuousOn.isOpen_inter_preimage P.isOpen ho
  have hpW : p ∈ W := ⟨hp,hq⟩
  have hc : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (f ∘ Φ) W :=
    hf.comp (P.smooth.mono inter_subset_left) inter_subset_right
  have he : ∀ᶠ q in 𝓝 p, mfderiv I J Φ q (gradient I g (f ∘ Φ) q) = gradient J h f (Φ q) := by
    filter_upwards [hw.eventually_mem hpW] with q hq
    exact P.gradient_map hg hq.1 ((hf.contMDiffAt (ho.mem_nhds hq.2)).mdifferentiableAt
      (by simp)) hh
  exact trace_intertwine (L := (mfderiv I J Φ p).toLinearMap) (P.bijective hg hp)
    (hg.vectorDerivative (gradient I g (f ∘ Φ)) p).toLinearMap
    (hh.vectorDerivative (gradient J h f) (Φ p)).toLinearMap
    (P.connection_entries hg hh hp hi (hg.gradient_entry_diff hw hpW hi hc)
      (hh.gradient_entry_diff ho hq (P.interior hg hp hi) hf) he)

end MetricTransport
end Curvature
