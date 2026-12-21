import Curvature.Registration.GaugeUniqueness.Pull

/-!
# Scalar waves in the image chart

Apply the local connection transformation to the forward harmonic map.
Trace its Christoffel term in the transported basis, then in the standard
basis. This identifies the coordinate gauge in the image without choosing
any global extensions of the Lorentzian metrics.

See `st:registration:gauge-uniqueness`.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Registration.Gauge

open Einstein
open Sobolev (axis Domain)


def connectionRow (g : Field) (μ : Fin 4) (x : X) : Chart.Form X :=
  (ContinuousLinearMap.compL ℝ X X ℝ (EuclideanSpace.proj μ)).comp
    (Chart.christoffel (metric g) x)

theorem connectionRow_apply (g : Field) (μ : Fin 4) (x u v : X) :
    connectionRow g μ x u v = Chart.christoffel (metric g) x u v μ := rfl

variable {U O : Set X} {g h : Field} {A : Prop} {b r : ℝ} {e : Map} {x : X} {Z : X → X}

private theorem wave_trace (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hu : MapsTo g U regular) (hz : ContDiffOn ℝ ∞ Z U) (hx : x ∈ U)
    (htr : ∀ u v, fderiv ℝ Z x (Chart.christoffel (metric g) x u v) =
      fderiv ℝ (fderiv ℝ Z) x u v +
        Chart.christoffel (metric h) (Z x) (fderiv ℝ Z x u) (fderiv ℝ Z x v))
    (μ : Fin 4) (hw : scalarWave g (fun y => Z y μ) x = 0) :
    (∑ i, ∑ j, (g x).val⁻¹ i j * connectionRow h μ (Z x)
      (fderiv ℝ Z x (axis i)) (fderiv ℝ Z x (axis j))) = 0 := by
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj μ
  have hd := (hz.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have he (i j) : L (fderiv ℝ Z x (Chart.christoffel (metric g) x (axis i) (axis j))) =
      ∑ k, christoffel (g x) (jet g x) k i j * fderiv ℝ (fun y => Z y μ) x (axis k) := by
    conv_lhs => rw [← (RicciCoordinates.basis 4).sum_repr
      (Chart.christoffel (metric g) x (axis i) (axis j))]
    simp only [map_sum,map_smul,smul_eq_mul,RicciCoordinates.basis_apply,
      RicciCoordinates.basis_repr,christoffel_eq ho hg hu hx,project_deriv hd]
    rfl
  rw [← neg_zero,← hw,scalarWave]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← he,htr,map_add,second_component ho hz hx,← mul_neg]
  refine congrArg ((g x).val⁻¹ i j * ·) ?_
  change connectionRow h μ (Z x) _ _ =
    -(L _ - (L _ + connectionRow h μ (Z x) _ _))
  abel

private theorem connection_trace (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hu : MapsTo g U regular) (hx : x ∈ U) (μ : Fin 4) :
    Chart.metricTrace (metric g) (connectionRow g μ) x =
      ∑ i, ∑ j, (g x).val⁻¹ i j * christoffel (g x) (jet g x) μ i j := by
  rw [(isMetricOn ho hg hu).metricTrace_eq_sum hx (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    gram_metric]
  have hb (i : Fin 4) : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i = axis i :=
    RicciCoordinates.basis_apply i
  simp only [hb,connectionRow_apply,christoffel_eq ho hg hu hx]

namespace Harmonic

variable (p : Harmonic O b r g A e) (hg : Datum O b r g)
include p hg

private theorem trace_zero {y : X} (hy : y ∈ e.source) (hx : e y ∈ zone g e) (μ : Fin 4) :
    Chart.metricTrace (metric (changed g e)) (connectionRow (changed g e) μ) (e y) = 0 := by
  have hp : y ∈ e.source ∩ e ⁻¹' zone g e := ⟨hy,hx⟩
  have ht := p.forward hg
  let L := fderiv ℝ e y
  let D := LinearEquiv.ofBijective L.toLinearMap ⟨ht.injective hp,ht.surjective hp⟩
  let B := (RicciCoordinates.basis 4).map D
  have hb (i) : B i = fderiv ℝ e y (axis i) := by
    rw [show B = _ from rfl, Basis.map_apply,RicciCoordinates.basis_apply]
    rfl
  have hm : Chart.gram (metric (changed g e) (e y)) B = (g y).val := by
    ext i j
    rw [Chart.gram_apply,hb,hb,← ht.metric _ hp,metric_axis]
  rw [ht.target.metricTrace_eq_sum hx B,hm]
  simp only [hb]
  exact wave_trace e.open_source (hg.smooth.mono p.subset) (hg.units.mono_left p.subset)
    p.smooth hy (ht.christoffel_map hp) μ (p.waves y hy μ)

theorem gauge_zero (hx : x ∈ zone g e) (j : Fin 4) : C (changed g e) j x = 0 := by
  have hu : MapsTo (changed g e) (zone g e) regular := fun _ hz => admissible_regular hz.2
  have hs := (p.changed_smooth hg).mono (show zone g e ⊆ e.target from inter_subset_left)
  have he (μ) : Chart.metricTrace (metric (changed g e)) (connectionRow (changed g e) μ) x = 0 := by
    have H := p.trace_zero hg (e.map_target hx.1) (show e (e.symm x) ∈ zone g e by
      rwa [e.right_inv hx.1]) μ
    rwa [e.right_inv hx.1] at H
  rw [C,gauge_contraction (hu hx)]
  simp only [← connection_trace (p.zone_open hg) hs hu hx,he,mul_zero,Finset.sum_const_zero]

theorem reduced (hx : x ∈ zone g e) (hb : e.symm x 0 < b) : reducedAt (changed g e) x := by
  have hh (i : Fin 4) : C (changed g e) i =ᶠ[𝓝 x] fun _ => 0 :=
    ((p.zone_open hg).eventually_mem hx).mono fun _ hy => p.gauge_zero hg hy i
  have hd (i : Fin 4) : fderiv ℝ (C (changed g e) i) x = 0 :=
    (hh i).fderiv_eq.trans (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).fderiv
  intro i j
  simp only [nablaC,p.vacuum hg hx hb,p.gauge_zero hg hx,hd,zero_apply,mul_zero,
    Finset.sum_const_zero,sub_zero,add_zero]

end Harmonic
end Curvature.Registration.Gauge
