import Curvature.Initial.Annulus.Auxiliary.Geometric.Partials
import Curvature.Initial.Annulus.Auxiliary.Geometric.Four
import Curvature.Initial.Annulus.Auxiliary.Geometric.Combine

/-!
# The scalar L² estimate

For `st:initial-defects:aux`, the first-order majorant belongs
to both L² and L⁴. Its square is in L², as are all second-order
terms. No smallness is needed in this estimate.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary.Geometric
open Parabolic.Graph (Field Ambient)
open Parabolic.Continuation (Data)
open RicciCoordinates (part)
set_option maxHeartbeats 450000
variable {g k : Field} {A : ℝ}

theorem majorant_bound (h : Data 1 (1/2) 2 g k) (hA : 0 ≤ A)
    (hc : cartesianNorm g k ≤ ENNReal.ofReal A) :
    Bound 2 (majorant g k) (1024*A*(1+A)) := by
  obtain ⟨hk,hd,hg,he⟩ := cartesian h.metric h.tensor hc
  have hs (i) := part_smooth h.metric i
  have ht (i) := part_smooth h.tensor i
  have hg' : HasCompactSupport (fun x => g x - 1) :=
    support (fun _ hx => sub_eq_zero.mpr (h.exterior _ hx).1)
  have hc' (i) : HasCompactSupport (part i g) := by
    rw [← part_sub]
    exact support_part hg' i
  have hk' : HasCompactSupport k := support fun _ hx => (h.exterior _ hx).2
  have h₁ : Bound 2 (first g k) (A+3*A) :=
    (Bound.of_norm h.tensor.continuous hA hk).add (Bound.sum
      (fun i => Bound.of_norm (hs i).continuous hA (hg i)) (by norm_num)) (by norm_num)
  have h₂ : Bound 2 (second g k) (3*A+3*(3*A)) :=
    (Bound.sum (fun i => Bound.of_norm (ht i).continuous hA (hd i)) (by norm_num)).add
      (Bound.sum (fun i => Bound.sum (fun j => Bound.of_norm
        (part_smooth (hs j) i).continuous hA (he i j)) (by norm_num)) (by norm_num)) (by norm_num)
  have h₄ : Bound 4 (first g k) (8*A+3*(8*A)) :=
    (Bound.of_norm h.tensor.continuous (by positivity) (four h.tensor hk' hA hk hd)).add
      (Bound.sum (fun i => Bound.of_norm (hs i).continuous (by positivity)
        (four (hs i) (hc' i) hA (hg i) (fun j => he j i))) (by norm_num)) (by norm_num)
  exact (((h₁.add h₂ (by norm_num)).add h₄.square (by norm_num)).mono (by linarith))

end Curvature.Initial.Annulus.Auxiliary.Geometric
