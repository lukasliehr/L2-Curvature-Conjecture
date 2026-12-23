import Curvature.Exterior.PhaseInput
import Curvature.Exterior.WaveFormula
import Curvature.Optical.Buffer.Angular.PhaseBox
import Curvature.Optical.Buffer.ExteriorFields

/-!
# The wave operator of the slab and the wave of the exterior estimates

The phase estimates of `st:a16-exterior:phase` use the coordinate formula of the wave operator at
inner times and its limits at the caps. The wave operator of the slab uses derivatives within the
closed slab. Both agree on the whole slab, since the second one is continuous up to the caps.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation.PrefixHeat

open Angular (Space Sphere)
open Chart (Form scalarHessian scalarLaplace)
open Exterior (ScaledPhase)
open Exterior.WaveFormula (metric phase)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (coefMatrix form_eq)
open Optical.Slab (side)
open Optical.SlabCalculus (Regular box metricTrace metricTrace_basis metricTrace_eq ofNormal
  formIn_normal)

section Inner

variable {J : Time.Domain} (D : NormalSlab J Space Space) {v : ℝ × Space → ℝ}
    {W : Set (ℝ × Space)} {g : ℝ × Space → Form (ℝ × Space)} {p : ℝ × Space}

/-- On an open part of the slab `box` is the trace of the coordinate Hessian. -/
theorem box_inside (hW : IsOpen W) (hs : W ⊆ side J.carrier Space) (hg : EqOn g D.metric W)
    (hp : p ∈ W) : box D v p = scalarLaplace g v p := by
  let χ := chartAt Space p.2
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,Space) ∞ Space := chart_mem_maximalAtlas _
  have hr : Optical.SlabCalculus.region J χ = side J.carrier Space := by
    ext z
    exact ⟨fun h => ⟨h.1,mem_univ _⟩,fun h => ⟨h.1,mem_univ _⟩⟩
  have hz : p ∈ Optical.SlabCalculus.region J χ := hr ▸ hs hp
  have hm : ∀ z ∈ W, (ofNormal D).inChart χ z = g z := fun z hw =>
    ((formIn_normal D hχ (hr ▸ hs hw)).trans (congrFun (metricIn_space D p.2) z)).trans
      (hg hw).symm
  have hn : W ∈ 𝓝 p := hW.mem_nhds hp
  have hi : (g p).IsInvertible := hm p hp ▸ (ofNormal D).inChart_invertible hχ hz
  have hsy (X Y : ℝ × Space) : g p X Y = g p Y X := by
    rw [← hm p hp]
    exact (ofNormal D).inChart_symm hχ hz X Y
  have h1 : ∀ z ∈ W, Optical.SlabCalculus.first J χ v z = fderiv ℝ v z := fun z hw => by
    rw [Optical.SlabCalculus.first,hr]
    exact fderivWithin_of_mem_nhds (mem_of_superset (hW.mem_nhds hw) hs)
  have h2 : Optical.SlabCalculus.second J χ v p = fderiv ℝ (fderiv ℝ v) p := by
    rw [Optical.SlabCalculus.second,hr,fderivWithin_of_mem_nhds (mem_of_superset hn hs)]
    exact EventuallyEq.fderiv_eq (mem_of_superset hn h1)
  have h3 : (ofNormal D).connection χ p = Chart.christoffel g p := by
    have he : fderivWithin ℝ ((ofNormal D).inChart χ) (side J.carrier Space) p =
        fderiv ℝ g p := by
      rw [fderivWithin_of_mem_nhds (mem_of_superset hn hs)]
      exact EventuallyEq.fderiv_eq (mem_of_superset hn hm)
    rw [Optical.SlabCalculus.SlabMetric.connection,he,hm p hp]
    rfl
  have h4 (X Y : ℝ × Space) : (ofNormal D).hessian χ v p X Y = scalarHessian g v p X Y := by
    rw [Optical.SlabCalculus.SlabMetric.hessian_apply,h2,h1 p hp,h3]
    rfl
  let b := finBasisOfFinrankEq ℝ (ℝ × Space) (n := 4) (by simp)
  have h5 : box D v p = metricTrace (g p) b ((ofNormal D).hessian χ v p) := by
    rw [← hm p hp]
    refine ((ofNormal D).waveIn_eq _ hχ hz v).trans ?_
    exact metricTrace_basis ((hm p hp).symm ▸ hi) ((hm p hp).symm ▸ hsy) _ b _
  rw [h5,metricTrace_eq hi hsy,scalarLaplace,Chart.metricTrace,Chart.traceL_eq_sum _ b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h4]
  have h6 := hsy ((g p).inverse (scalarHessian g v p (b a)))
    ((g p).inverse (b.coord a).toContinuousLinearMap)
  rw [hi.self_apply_inverse,hi.self_apply_inverse] at h6
  exact h6

end Inner

section Caps

variable {S Λ R R₀ : ℝ} {pos : 0 < S} (D : NormalSlab (Time.Domain.closedInterval pos) Space Space)
    (d : ScaledPhase Λ R R₀ S)

/-- The coordinate metric of the exterior phase is the metric of the slab. -/
theorem flat_metric_eq (hn : ∀ t ∈ Icc 0 S, ∀ x, d.n (t,x) = D.n (t,x))
    (hg : ∀ t ∈ Icc 0 S, ∀ x, d.g (t,x) = coefMatrix (D.slice (t,x))) {z : ℝ × Space}
    (hz : z.1 ∈ Icc 0 S) : metric d z = D.metric z := by
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun w => ?_
  rw [Exterior.WaveFormula.metric_apply,Optical.PhaseSlab.metric_slice,
    Exterior.WaveFormula.leaf,hg z.1 hz z.2,form_eq,hn z.1 hz z.2]

/-- The wave of the exterior estimates is the wave operator of the slab, also at both caps. -/
theorem wave_eq_box (hn : ∀ t ∈ Icc 0 S, ∀ x, d.n (t,x) = D.n (t,x))
    (hg : ∀ t ∈ Icc 0 S, ∀ x, d.g (t,x) = coefMatrix (D.slice (t,x))) (θ : Sphere)
    (hv : Regular Space (Time.Domain.closedInterval pos) 2 (phase d θ)) {t : ℝ}
    (ht : t ∈ Icc 0 S) (x : Space) :
    Exterior.WaveFormula.wave d t x θ = box D (phase d θ) (t,x) := by
  have hc : ContinuousOn (box D (phase d θ)) (side (Icc 0 S) Space) := by
    have h := (Optical.SlabCalculus.box_regular D (m := 0) hv) (chartAt Space (0:Space))
      (chart_mem_maximalAtlas _)
    exact h.continuousOn.mono fun z hz => ⟨hz.1,mem_univ _⟩
  have h1 : Tendsto (fun s : ℝ => box D (phase d θ) (s,x)) (𝓝[Ioo 0 S] t)
      (𝓝 (box D (phase d θ) (t,x))) := by
    refine (hc (t,x) ⟨ht,mem_univ _⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩)
    · exact ((Continuous.prodMk_left x).tendsto t).mono_left nhdsWithin_le_nhds
    · exact mem_of_superset self_mem_nhdsWithin fun s hs => ⟨Ioo_subset_Icc_self hs,mem_univ _⟩
  have h2 : (fun s : ℝ => box D (phase d θ) (s,x)) =ᶠ[𝓝[Ioo 0 S] t]
      fun s => scalarLaplace (metric d) (phase d θ) (s,x) := by
    refine mem_of_superset self_mem_nhdsWithin fun s hs => ?_
    exact box_inside D (W := Ioo 0 S ×ˢ univ) (isOpen_Ioo.prod isOpen_univ)
      (fun z hz => ⟨Ioo_subset_Icc_self hz.1,mem_univ _⟩)
      (fun z hz => flat_metric_eq D d hn hg (Ioo_subset_Icc_self hz.1)) ⟨hs,mem_univ _⟩
  haveI : (𝓝[Ioo 0 S] t).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot,closure_Ioo pos.ne]
    exact ht
  exact (h1.congr' h2).limUnder_eq

end Caps

end Curvature.Aggregation.PrefixHeat
