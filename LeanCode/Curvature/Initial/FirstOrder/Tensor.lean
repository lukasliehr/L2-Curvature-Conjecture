import Curvature.Initial.FirstOrder.Tensor.Compatibility
import Curvature.Initial.FirstOrder.Tensor.Frame
import Curvature.Initial.FirstOrder.Tensor.Partial

/-!
# Geometric specialization of the component estimates

Lemma 53.14 (`st:fd067-1:graph-first-order`). The ranks and real
multiplicity determine the comparison constant before the domain,
metric and tensor fields are supplied.
-/

open Filter MeasureTheory Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.FirstOrder.Tensor
open Parabolic.Graph (Field Label Plane Ambient)
open Continuity (region)
open SpatialBounds (partialLength)

variable {m r s : ℕ} {b : ℝ} {g : Field} {f dt : Label → ℝ}

def K (m r s : ℕ) := max (comparison m r s) (partialK r s (comparison m r s))

theorem components (h : GraphMeasures.Data b g f dt) (T : TField m r s)
    (hT : ∀ i, ContDiffOn ℝ 1 (entry T i) (region b f)) :
    Components b g f (entry T) (size g T) (derivSize b g f T) (K m r s) := by
  have hc := comparison_one m r s
  have h₀ (x : Ambient) : 0 ≤ size g T x := length_nonneg ..
  have h₁ (x : Ambient) : 0 ≤ derivSize b g f T x := Real.sqrt_nonneg _
  refine ⟨hc.trans (le_max_left ..), continuous_size h hT,derivative_continuous h hT,
    fun x _ => h₀ x,fun x _ => h₁ x,square_smooth h hT,fun _ => compatible h hT,hT,?_,?_,?_⟩
  · intro i x _
    exact (upper h x (values T x) i).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (h₀ x))
  · intro x _
    exact (lower h x (values T x)).trans (mul_le_mul_of_nonneg_right (le_max_left ..)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  · intro i x hx
    exact (partialBound h T hc (upper h) (directional h T) i hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..)
        (add_nonneg (h₁ _) (mul_nonneg (Real.sqrt_nonneg _) (h₀ _))))

end Curvature.Initial.FirstOrder.Tensor
