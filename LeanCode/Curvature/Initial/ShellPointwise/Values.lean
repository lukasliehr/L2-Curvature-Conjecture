import Curvature.Initial.ShellPointwise.Hessian
import Curvature.Initial.CoreAgreement.Arrays
import Curvature.Initial.SelectedGradientBounds
import Curvature.Initial.ShellOuter.Fields

/-!
# Pointwise lapse and normal errors in the two metrics

On the open core, use the angular variations of the very same
strip. On its complement, all the components occur among the
exterior rows, including the three components of each ordered
round Hessian entry.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ShellPointwise
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open Inversion (Seed)
open CapArea (frame)
open SelectedCartesian (da dN core core_open mem_outer)
open Bounds (GraphData Regular)
open RicciCoordinates (Mat form)
open Sobolev (axis classicalGradient)
open ShellOuter (Control)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


variable {C η : ℝ} {g k : Field} {u : Seed} {r : Regular g u}
    {w : Sphere} {x : Ambient}
open Cap.Outer (actual V)
open ForcedStrip (Datum Types Phase)
open CoreAgreement (Match direction)
open SelectedGradientBounds (scale scale_one angular_errors normal_error)

theorem errors_of_entries {B : ℝ} (hb : 0 ≤ B)
    (ha : |r.a w x - 1| ≤ B)
    (hda : ∀ i, |da r w x i| ≤ B) (hn : ∀ j, |(r.N w x - w.val) j| ≤ B)
    (hdn : ∀ i j, |dN r w x (i,j)| ≤ B) (h₂ : ddN r w x ≤ 4 * B) :
    errors r w x ≤ 16 * B := by
  have hv := euclidean (da r w x) hb hda
  have he := euclidean (r.N w x - w.val) hb hn
  have ht := euclidean (dN r w x) hb (fun i => hdn i.1 i.2)
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at hv he ht
  unfold errors
  linarith only [ha,hv,he,ht,h₂]

theorem outside (h : Control r k C η) (w : Sphere) (hx : x ∈ coreᶜ) :
    errors r w x ≤ 16 * C * η := by
  have hv (i) : |V (frame w) (actual g k u) x i| ≤ C * η :=
    (PiLp.norm_apply_le _ _).trans (h.V_le (frame w) (mem_region hx))
  rw [mul_assoc]
  refine errors_of_entries h.nonneg ?_ (fun i => ?_) (fun j => ?_) (fun i j => ?_)
    (length_le (smooth_error r x w) h.nonneg (fun i l j => ?_))
  · rw [← h.V_a]; exact hv _
  · rw [← h.V_da]; exact hv _
  · rw [← h.V_N]; exact hv _
  · rw [← h.V_dN]; exact hv _
  rw [← h.V_ddN]
  exact hv _

variable {τ : Types} {CL : ℝ} {F : Phase} {g₀ k₀ : Field}
    (H : Datum τ CL η g₀ k₀ F) (hs : η ≤ ForcedStrip.Second.threshold CL) (hm : Match g₀ F r)

include H hs hm

theorem inside (w : Sphere) (hx : x ∈ core) :
    errors r w x ≤ 16 * scale CL * η := by
  have hc := H.ambient.constant
  have he := H.ambient.positive.le
  have hi := (hm.inside w hx).1
  have hB := mul_nonneg (zero_le_one.trans (scale_one hc)) he
  have hl : CL * η ≤ scale CL * η := mul_le_mul_of_nonneg_right (le_max_left ..) he
  rw [mul_assoc]
  refine errors_of_entries hB ?_ (fun i => ?_) (fun j => ?_) (fun i j => ?_)
    (length_of_diagonal (smooth_error r x w) hB ?_)
  · rw [hm.lapse w hx]
    exact (ForcedStrip.Volume.lapse_bound H w x hi).trans hl
  · rw [hm.da H w hx]
    exact (angular_errors H hs (direction w i) hi).1
  · rw [hm.normal w hx]
    exact (PiLp.norm_apply_le _ _).trans ((normal_error H hi).trans hl)
  · rw [hm.dN H w hx]
    exact (PiLp.norm_apply_le _ j).trans (angular_errors H hs (direction w i) hi).2.1
  intro v hv
  let d := SelectedRound.direction v hv
  have hj := (angular_errors H hs d hi).2.2
  rw [sub_neg_eq_add,← (hm.error H d hx).2] at hj
  exact hj

def cost (CL C : ℝ) := 16 * max (scale CL) C

omit H hs hm in
theorem cost_one (h : 1 ≤ CL) (C : ℝ) : 1 ≤ cost CL C :=
  one_le_mul_of_one_le_of_one_le (by norm_num) ((scale_one h).trans (le_max_left ..))

theorem pointwise (h : Control r k C η) (w : Sphere) (x : Ambient) :
    errors r w x ≤ cost CL C * η := by
  unfold cost
  by_cases hx : x ∈ core
  · exact (inside H hs hm w hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num)) H.ambient.positive.le)
  exact (outside h w hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num)) H.ambient.positive.le)

end Curvature.Initial.ShellPointwise
