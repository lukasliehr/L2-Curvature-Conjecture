import Curvature.Initial.ForcedStrip.VectorTrace.Plane.Product

/-!
# The product estimates for the vector trace argument

Proposition 49.20, `st:initial-angular:vector-trace-prop`. The two
derivative slots are ordered. The lower estimate counts three
Cartesian components and the upper estimate counts four ordered
pairs. No leaf area factor enters the product integral.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace.Fields
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open Phase (coordinate)
open Norms (timeMeasure timeLp mixedH horizontal)
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {F : Phase} {g : Field} {w : Sphere} {V : Ambient → Ambient} {c : Ambient}
    {T : Ambient → AmbientTensor 0 2} {B : Ambient → AmbientTensor 1 1}
    {ε : ℝ} (H : Fields F g w V T B c ε)
include H

theorem horizontal_lower :
    horizontal F w 2 2 (coordinate (V - fun _ => c)) ≤
      horizontal F w 2 0 (coordinate (V - fun _ => c)) +
      3 * eLpNorm (fun z : Label => ∑ i, R F w V c z.1 i i z.2) 2
        (volume.restrict (box 2)) := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun k _ => H.lower_component k).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num [horizontal]

theorem upper_component (i j : Fin 2) (k : Fin 3) :
    eLpNorm (fun z : Label => R F w V c z.1 i j z.2 k) 2 (volume.restrict (box 2)) ≤
      mixedH F w 2 2 (coordinate (V - fun _ => c) k) := by
  have hm : AEStronglyMeasurable (fun z : Label => R F w V c z.1 i j z.2 k)
      (volume.restrict (box 2)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable (H.R_measurable i j)
  rw [← Planar.product hm]
  refine le_trans (le_of_eq (time_congr ?_))
    (mixed_upper (regular_component (regular_remainder H.regular c) k) (H.path k) i j)
  filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc]
    with s hs
  exact eLpNorm_congr_ae (.of_forall fun y => R_coordinate H.regular c hs i j k y)

theorem vector_upper (i j : Fin 2) :
    eLpNorm (fun z : Label => R F w V c z.1 i j z.2) 2 (volume.restrict (box 2)) ≤
      horizontal F w 2 2 (coordinate (V - fun _ => c)) := by
  let f (k : Fin 3) (z : Label) := ‖R F w V c z.1 i j z.2 k‖
  have hm (k : Fin 3) : AEStronglyMeasurable (f k) (volume.restrict (box 2)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable (H.R_measurable i j)).norm
  refine (eLpNorm_mono ?_).trans ((eLpNorm_sum_le (s := Finset.univ)
    (fun k _ => hm k) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (Finset.sum_le_sum fun k _ => ?_))
  · intro z
    rw [Finset.sum_apply,Real.norm_of_nonneg (Finset.sum_nonneg fun k _ =>
      show 0 ≤ f k z from norm_nonneg _)]
    apply le_of_sq_le_sq _ (Finset.sum_nonneg fun k _ => norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
  · unfold f
    rw [eLpNorm_norm]
    exact H.upper_component i j k

theorem ordered_upper :
    eLpNorm (fun z : Label => ∑ i, ∑ j, ‖R F w V c z.1 i j z.2‖) 2
      (volume.restrict (box 2)) ≤ 4 * horizontal F w 2 2 (coordinate (V - fun _ => c)) := by
  let f (i j : Fin 2) (z : Label) := ‖R F w V c z.1 i j z.2‖
  let A := horizontal F w 2 2 (coordinate (V - fun _ => c))
  have hm (i j : Fin 2) : AEStronglyMeasurable (f i j) (volume.restrict (box 2)) :=
    (H.R_measurable i j).norm
  have h (i j : Fin 2) : eLpNorm (f i j) 2 (volume.restrict (box 2)) ≤ A := by
    unfold f
    rw [eLpNorm_norm]
    exact H.vector_upper i j
  have hu (i : Fin 2) : eLpNorm (f i 0 + f i 1) 2 (volume.restrict (box 2)) ≤ A + A :=
    (eLpNorm_add_le (hm i 0) (hm i 1) (by norm_num)).trans (add_le_add (h i 0) (h i 1))
  simp only [Fin.sum_univ_two]
  refine (eLpNorm_add_le ((hm 0 0).add (hm 0 1)) ((hm 1 0).add (hm 1 1))
    (by norm_num)).trans ((add_le_add (hu 0) (hu 1)).trans_eq ?_)
  change A + A + (A + A) = 4 * A
  ring

end Curvature.Initial.ForcedStrip.VectorTrace.Fields
