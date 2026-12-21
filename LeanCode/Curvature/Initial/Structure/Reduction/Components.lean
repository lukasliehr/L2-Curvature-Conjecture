import Curvature.Initial.Structure.Reduction.Frame
import Curvature.Initial.Structure.Reduction.Expansion
import Curvature.Initial.Structure.Motion

/-!
# Components of the commuted divergence

For Lemma 49.14 use a single orthonormal frame. Keep the two
covariant slots distinct when expanding the curvature terms.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data
open Tensor
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g k : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M} (e : Basis Spatial ℝ (TangentSpace 𝓘(ℝ,V) p))
    (he : Observer.OrthoFrame (g p).toBilinForm e)

local notation "I" => 𝓘(ℝ,V)
local notation "N" => normal g u
local notation "b₀" => finBasis ℝ V


private theorem repr_sum {W : Type*} [AddCommGroup W] [Module ℝ W]
    (b : Basis Spatial ℝ W) (f : W →ₗ[ℝ] ℝ) (v : W) :
    f v = ∑ i, b.repr v i * f (b i) := by
  conv_lhs => rw [← b.sum_repr v]
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]

private theorem derivative_sum (A : Tensor (TangentSpace I p) 0 3)
    (v : TangentSpace I p) (i j : Spatial) :
    Optical.value A ![v,e i,e j] =
      ∑ l, e.repr v l * Optical.value A ![e l,e i,e j] := by
  letI := tangent_finite I p
  let F := (covariantEquiv _ 3 A).toLinearMap ![0,e i,e j] 0
  have hh (w) : F w = Optical.value A ![w,e i,e j] := by
    have hu : Function.update ![0,e i,e j] 0 w = ![w,e i,e j] := by
      funext a; fin_cases a <;> simp [Function.update]
    rw [show F w = _ from MultilinearMap.toLinearMap_apply _ _ _ _,hu,
      Optical.value,← covariant_apply]
  simpa only [hh] using repr_sum e F v

include he in
theorem curvature_sum (i l j : Spatial) :
    e.repr (D.metric.mixed p (e i) (N p) (e j)) l =
      ∑ a, e.repr (N p) a * RicciNorm.array D.metric p e i a l j := by
  let F := (D.metric.jet 0 p).toMultilinearMap.toLinearMap ![e i,0,e l,e j] 1
  have hh (w) : F w = D.metric.four p (e i) w (e l) (e j) := by
    have hu : Function.update ![e i,0,e l,e j] 1 w = ![e i,w,e l,e j] := by
      funext a; fin_cases a <;> simp [Function.update]
    rw [show F w = _ from MultilinearMap.toLinearMap_apply _ _ _ _,hu]
    rfl
  rw [← he.coord]
  have H := repr_sum e F (N p)
  simp_rw [hh] at H
  rw [D.metric.toSmoothMetric.lower_mixed (e i) (N p) (e l) (e j)] at H
  exact H

include he in
theorem derivative_sum_normal (hp : p ∈ U) (i j : Spatial) :
    Optical.value (covariantDerivative b₀ D.metric.toSmoothMetric (ofFormField k) p)
      ![D.metric.vectorDerivative N p (e i),e i,e j] =
    ∑ l, (D.theta p (e i) (e l) + e.repr (N p) i * e.repr (D.alpha p) l) *
      D.derivative₃ k e l i j := by
  rw [derivative_sum e]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h : e.repr (D.metric.vectorDerivative N p (e i)) l =
      D.theta p (e i) (e l) + e.repr (N p) i * e.repr (D.alpha p) l := by
    rw [← he.coord,← he.coord,← he.coord]
    exact (D.derivative_pair hp _ _).trans (by rw [D.metric.symm p (e i) (N p)]; rfl)
  rw [h]
  rfl

include he in
theorem two_slots_sum (i j : Spatial) :
    k p (D.metric.mixed p (e i) (N p) (e i)) (e j) +
      k p (e i) (D.metric.mixed p (e i) (N p) (e j)) =
      ∑ l, ∑ a, e.repr (N p) a *
        (k p (e l) (e j) * RicciNorm.array D.metric p e i a l i +
         k p (e i) (e l) * RicciNorm.array D.metric p e i a l j) := by
  have h₁ := repr_sum e ((k p).toBilinForm.flip (e j))
    (D.metric.mixed p (e i) (N p) (e i))
  have h₂ := repr_sum e ((k p).toBilinForm (e i))
    (D.metric.mixed p (e i) (N p) (e j))
  refine (congrArg₂ (· + ·) h₁ h₂).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [D.curvature_sum e he,D.curvature_sum e he,Finset.sum_mul,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  change _ * k p (e l) (e j) + _ * k p (e i) (e l) = _
  ring

end Curvature.Initial.LocalLevels.Data
