import Curvature.Einstein.GaugeWave.General
import Curvature.Einstein.Reduced

/-!
# Gauge wave equation

`st:einstein-a:gauge-wave`. In the fixed coordinates the contracted
Christoffel components are regarded as a covector. The second derivative
below has the two differentiating slots first. The formula is expanded
in the entries needed for the linear system on a cone.
-/

open Filter Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Einstein

open Sobolev (axis)

def nabla2C (g : X → Sym 4) (x : X) (a b ν : Fin 4) : ℝ :=
  fderiv ℝ (fun y => nablaC g y b ν) x (axis a) -
    (∑ i, christoffel (g x) (jet g x) i a b * nablaC g x i ν) -
    ∑ i, christoffel (g x) (jet g x) i a ν * nablaC g x b i

variable {U : Set X} {g : X → Sym 4} {x : X} {K : Region}
    (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hd : MapsTo g U regular)

include ho hg hd

theorem nabla2C_eq (hx : x ∈ U) (a b ν : Fin 4) :
    nabla2C g x a b ν =
      Chart.formD (metric g) (Chart.oneFormD (metric g) (covector g))
        x (axis a) (axis b) (axis ν) := by
  let T := Chart.oneFormD (metric g) (covector g)
  have ht : DifferentiableAt ℝ T x :=
    (((isMetricOn ho hg hd).smooth_oneFormD (covector_smooth ho hg hd)).contDiffAt
      (ho.mem_nhds hx)).differentiableAt (by simp)
  have he : (fun y => nablaC g y b ν) =ᶠ[𝓝 x] fun y => T y (axis b) (axis ν) :=
    (ho.eventually_mem hx).mono fun _ hy => nablaC_eq ho hg hd hy b ν
  have ha := Chart.hasFDerivAt_eval (Chart.hasFDerivAt_eval ht.hasFDerivAt (axis b)) (axis ν)
  have hc (j) : Chart.christoffel (metric g) x (axis a) (axis j) =
      ∑ i, christoffel (g x) (jet g x) i a j • axis i := by
    conv_lhs => rw [← (RicciCoordinates.basis 4).sum_repr
      (Chart.christoffel (metric g) x (axis a) (axis j))]
    simp only [RicciCoordinates.basis_repr,RicciCoordinates.basis_apply,
      christoffel_eq ho hg hd hx]
    rfl
  change _ = Chart.formD (metric g) T x (axis a) (axis b) (axis ν)
  rw [nabla2C, Chart.formD_apply ht, he.fderiv_eq, ha.fderiv, hc b, hc ν]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,nablaC_eq ho hg hd hx]
  exact sub_sub _ _ _

/-- Scalar trace and the covector wave operator with its positive Ricci
term. The derivation needs only nonsingularity of the symmetric field. -/
theorem gauge_wave_regular (hr : ∀ y ∈ U, reducedAt g y) (hx : x ∈ U) :
    Chart.scalarCurvature (metric g) x =
      (∑ i, ∑ j, (g x).val⁻¹ i j * nablaC g x i j) ∧
    ∀ ν, (∑ a, ∑ b, (g x).val⁻¹ a b * nabla2C g x a b ν) +
      (∑ i, ∑ j, Chart.ricci (metric g) x (axis ν) (axis i) * (g x).val⁻¹ i j * C g j x) = 0 := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hb (i) : b i = axis i := RicciCoordinates.basis_apply i
  have hgram : Chart.gram (metric g x) b = (g x).val := gram_metric _ _
  have hm := isMetricOn ho hg hd
  have he (y) (hy : y ∈ U) (v w : X) :
      2 * Chart.ricci (metric g) y v w =
        Chart.oneFormD (metric g) (covector g) y v w +
          Chart.oneFormD (metric g) (covector g) y w v := by
    rw [(reduced_iff ho hg hd hy).mp (hr y hy) v w]
    ring
  constructor
  · rw [hm.reduced_trace hx he,hm.metricTrace_eq_sum hx b,hgram]
    simp only [hb,nablaC_eq ho hg hd hx]
  · intro ν
    have H := hm.reduced_wave_components hx b he (covector_smooth ho hg hd) (axis ν)
    simp only [hgram,hb,covector_axis] at H
    simpa only [nabla2C_eq ho hg hd hx] using H

omit hd in
theorem gauge_wave (hk : MapsTo g U K.carrier) (hr : ∀ y ∈ U, reducedAt g y) (hx : x ∈ U) :
    Chart.scalarCurvature (metric g) x =
      (∑ i, ∑ j, (g x).val⁻¹ i j * nablaC g x i j) ∧
    ∀ ν, (∑ a, ∑ b, (g x).val⁻¹ a b * nabla2C g x a b ν) +
      (∑ i, ∑ j, Chart.ricci (metric g) x (axis ν) (axis i) * (g x).val⁻¹ i j * C g j x) = 0 :=
  gauge_wave_regular ho hg (fun _ hy => K.unit (hk hy)) hr hx

end Curvature.Einstein
