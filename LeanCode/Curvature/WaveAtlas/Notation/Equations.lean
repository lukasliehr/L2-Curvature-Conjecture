import Curvature.Einstein.CanonicalData
import Curvature.Einstein.Harmonic
import Curvature.Einstein.Ricci.Open
import Curvature.Einstein.Spacetime

/-!
# Canonical wave data and the scalar wave operator

Items (1) and (4) of `st:wave-atlas:notation`. Coordinate time
is slot zero. Spatial indices are the three remaining slots.
Contracting the Christoffel symbols gives the four coordinate waves
with a minus sign. Their vanishing removes the first-order term of
the scalar equation.
-/

open Filter MeasureTheory Metric Module Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas

open Einstein
open Sobolev (axis)

abbrev Target := Einstein.X

def partials {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Target → E) (x : Target) (i : Fin 4) := fderiv ℝ f x (axis i)

def spatialPartials {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Target → E) (x : Target) (i : Fin 3) := partials f x i.succ

def contracted (g : Target → Sym 4) (x : Target) (k : Fin 4) :=
  ∑ i, ∑ j, (g x).val⁻¹ i j * christoffel (g x) (jet g x) k i j

theorem harmonic (g : Target → Sym 4) (x : Target) :
    (∀ i, scalarWave g (coordinate i) x = 0) ↔ ∀ i, contracted g x i = 0 := by
  simp only [wave_coordinate,neg_eq_zero,contracted]

theorem scalar_wave (g : Target → Sym 4) (u : Target → ℝ) (x : Target) :
    scalarWave g u x =
      (∑ i, ∑ j, (g x).val⁻¹ i j * fderiv ℝ (fun y => partials u y j) x (axis i)) -
      ∑ k, contracted g x k * partials u x k := by
  simp only [scalarWave,partials,mul_sub,Finset.sum_sub_distrib]
  refine congrArg (_ - ·) ?_
  simp only [contracted,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm (f := fun k i => ∑ j,
    (g x).val⁻¹ i j * (christoffel (g x) (jet g x) k i j * fderiv ℝ u x (axis k)))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem harmonic_scalar {g : Target → Sym 4} (u : Target → ℝ) {x : Target}
    (h : ∀ i, scalarWave g (coordinate i) x = 0) :
    scalarWave g u x =
      ∑ i, ∑ j, (g x).val⁻¹ i j * fderiv ℝ (fun y => partials u y j) x (axis i) := by
  rw [scalar_wave]
  simp only [(harmonic g x).mp h,zero_mul,Finset.sum_const_zero,sub_zero]

theorem wave_trace {g : Target → Sym 4} {U : Set Target}
    (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hd : MapsTo g U regular)
    {u : Target → ℝ} (hu : ContDiffOn ℝ 2 u U) {x : Target} (hx : x ∈ U) :
    scalarWave g u x = Chart.scalarLaplace (metric g) u x := by
  rw [Chart.scalarLaplace,
    (isMetricOn ho hg hd).metricTrace_eq_sum hx (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    gram_metric,scalarWave]
  have hb (i : Fin 4) : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i = axis i :=
    RicciCoordinates.basis_apply i
  have hh : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.fderiv_of_isOpen ho (m := 1) (by norm_num)).contDiffAt
      (ho.mem_nhds hx)).differentiableAt one_ne_zero
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg ((g x).val⁻¹ i j * ·) ?_
  rw [hb,hb,Chart.scalarHessian,Chart.oneFormD_apply,
    (Chart.hasFDerivAt_eval hh.hasFDerivAt (axis j)).fderiv,ContinuousLinearMap.flip_apply]
  congr 1
  conv_rhs => rw [← (RicciCoordinates.basis 4).sum_repr
    (Chart.christoffel (metric g) x (axis i) (axis j))]
  simp only [map_sum,map_smul,smul_eq_mul,RicciCoordinates.basis_apply,
    RicciCoordinates.basis_repr,christoffel_eq ho hg hd hx]
  rfl

theorem reduced {g : Target → Sym 4} {U : Set Target}
    (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hd : MapsTo g U regular) :
    (∀ x ∈ U, reducedAt g x) ↔
      ∀ x ∈ U, ∀ i j, wave g x i j = (reducedSource (g x) (partials g x)).val i j :=
  (reduced_equation_iff ho hg hd).trans (equation_open ho _)

theorem canonical_data {U : Set SpatialVector} {h k : CanonicalData.Field}
    (p : CanonicalData.Patch U h k) {x : SpatialVector} (hx : x ∈ U) :
    let G := CanonicalData.data h k
    (G.1 x).val 0 0 = -1 ∧
    (∀ i : Fin 3, (G.1 x).val 0 i.succ = 0) ∧
    (∀ i j : Fin 3, (G.1 x).val i.succ j.succ = h x i j) ∧
    (∀ i j : Fin 3, (G.2 x).val i.succ j.succ = -2 * k x i j) := by
  simp [CanonicalData.data,p.g₀_val hx,p.g₁_val hx]

end Curvature.WaveAtlas
