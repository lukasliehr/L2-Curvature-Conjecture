import Curvature.Restart.GraphBounds.Metric
import Curvature.Restart.GraphProduct.Metric

/-!
# Lapse of the graph clock

Use the exact inverse-square identity before taking the square
root. This gives both the pointwise lower bound of Lemma 134.14
and the identity used to normalize the clock on the end.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Real Curvature.NormalFoliation
noncomputable section

namespace Curvature.Restart.GraphProduct
open Harmonic (X)
open NormalFoliation (Data)
open Graph
open Graph.Clock (speed slope graphMap spatialGradient)
local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,ℝ × X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    {J I : Opens ℝ}
    {g₀ : BilinearField S Y} {d : Data (E := X) I Y} {f : J × Y → I}
    {a C l U : ℝ} (h : GraphProduct g₀ d f a C l U)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

private theorem scalar_lapse {n F b x : ℝ} (hn : 0 < n) (hF : 0 < F)
    (hx : x = (- (n^2)⁻¹ + b) / F^2) (hb : b < (n^2)⁻¹) :
    (√(-x))⁻¹ = n * F / √(1 - n^2*b) ∧ F^2 * ((√(-x))⁻¹ ^ 2)⁻¹ = (n^2)⁻¹ - b := by
  have ht := sq_pos_of_pos hn
  have hd : 0 < (n^2)⁻¹ - b := sub_pos.mpr hb
  have he : -x = ((n^2)⁻¹-b) / F^2 := by rw [hx]; ring
  have hp := div_pos hd (sq_pos_of_pos hF)
  constructor
  · have hq : 1 - n^2*b = n^2 * ((n^2)⁻¹-b) := by
      rw [mul_sub,mul_inv_cancel₀ ht.ne']
    rw [he,Real.sqrt_div hd.le,Real.sqrt_sq hF.le,hq,Real.sqrt_mul ht.le,Real.sqrt_sq hn.le]
    have hs := Real.sqrt_pos.mpr hd
    field_simp
  · rw [he,inv_pow,inv_inv,Real.sq_sqrt hp.le,mul_div_cancel₀ _ (sq_pos_of_pos hF).ne']

include h

theorem complete_slice (t : J) : (h.riemannian t).LengthComplete :=
  h.complete_graph t (h.riemannian t)

theorem lapse_eq (q : J × Y) :
    let u := spatialGradient d f q
    Curvature.lapse A d.metric h.ordered.theta (graphMap f q) =
      d.lapseValue (graphMap f q) * Clock.speed X f q /
        √(1 - d.lapseValue (graphMap f q)^2 * d.h (f q) q.2 u u) :=
  (scalar_lapse (d.lapse_pos _) (h.ordered.positive q)
    (h.ordered.square d q) (h.ordered.spatial_bound d h.spacelike q)).1

theorem lapse_identity (q : J × Y) :
    let u := spatialGradient d f q
    Clock.speed X f q ^ 2 * (Curvature.lapse A d.metric h.ordered.theta (graphMap f q) ^ 2)⁻¹ =
      (d.lapseValue (graphMap f q)^2)⁻¹ - d.h (f q) q.2 u u :=
  (scalar_lapse (d.lapse_pos _) (h.ordered.positive q)
    (h.ordered.square d q) (h.ordered.spatial_bound d h.spacelike q)).2

theorem lapse_lower (q : J × Y) :
    l/C ≤ Curvature.lapse A d.metric h.ordered.theta (graphMap f q) := by
  let w := spatialGradient d f q
  let n := d.lapseValue (graphMap f q)
  have hn : 0 < n := d.lapse_pos _
  have hw : 0 ≤ d.h (f q) q.2 w w := by
    rcases eq_or_ne w 0 with hz|hz
    · simp [hz]
    exact ((d.riemannian (f q) (f q).property).positive q.2 _ hz).le
  have ht : d.h (f q) q.2 w w < (n^2)⁻¹ := h.ordered.spatial_bound d h.spacelike q
  have hm := sq_pos_of_pos hn
  have hp : 0 < 1 - n^2*d.h (f q) q.2 w w := by
    rw [sub_pos,← lt_inv_mul_iff₀ hm,mul_one]
    exact ht
  have he : √(1-n^2*d.h (f q) q.2 w w) ≤ 1 :=
    (Real.sqrt_le_one.mpr (sub_le_self _ (mul_nonneg hm.le hw)))
  rw [h.lapse_eq q]
  refine le_trans (b := n * Clock.speed X f q) ?_ ?_
  · rw [div_eq_mul_inv,mul_comm]
    exact mul_le_mul (h.lapse _).1 (h.speed q).1 h.lower.le hn.le
  · exact le_div_self (mul_nonneg hn.le (h.ordered.positive q).le)
      (Real.sqrt_pos.mpr hp) he

end Curvature.Restart.GraphProduct
