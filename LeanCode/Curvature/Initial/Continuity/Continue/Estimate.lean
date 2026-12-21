import Curvature.Initial.Continuity.Axes
import Curvature.Initial.Continuity.Bootstrap
import Curvature.Initial.Local.Maximal.Alternatives
import Curvature.Parabolic.Continuation.Sixth

/-!
# Uniform gaps on the improved incoming graph

Lemma 53.28 (`st:fd067-2:continue`). Apply the sixth-order estimate
on every proper prefix. The inverse perturbation estimate bounds the
metric length of the conormal from below uniformly in the plane.
-/

open Filter MeasureTheory Metric Set
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Continuity.Continue
open Parabolic
open Parabolic.Graph (Field Label Plane Ambient q W weight slope strip)
open Parabolic.Continuation
open RicciCoordinates (Mat form)

variable {C e S : ℝ} {g k : Field}

theorem weight_lower (h : InAxes C e g k) (x : Ambient) (p : Plane) :
    1/2 ≤ W (g x) p := by
  have hd := h.local_data.positive x
  have hg := (h.local_data.toData.deviation_le x).trans (h.local_data.small.trans ε₀_le)
  have hi : ‖euclideanOperator (g x)⁻¹‖ ≤ 2 := by
    refine (Graph.op_inverse hd (by norm_num : (0:ℝ) < 1/2)
      (fun v => (h.continuation.bounds x v).1)).trans ?_
    norm_num
  have he : ‖euclideanOperator ((g x)⁻¹-1)‖ ≤ 1/4 :=
    (Graph.op_difference hd).trans
      ((mul_le_mul hi hg (norm_nonneg _) (by norm_num)).trans (by norm_num))
  apply le_of_sq_le_sq _ (Graph.W_pos hd p).le
  rw [Graph.W_sq hd]
  refine le_trans ?_ (Graph.ambient_lower he (q p))
  rw [q,Graph.point_norm_sq]
  nlinarith [sq_nonneg ‖-p‖]

theorem obstruction (h : InAxes C e g k) (he : 3*C*e ≤ Threshold.ε)
    (u : Incoming g k ↑S) (hr : Local.Maximal.Restart g k) (hS : S ≤ 2)
    (hs : ∀ w ∈ strip (Ico (-2) S), ‖slope u.solution.f w‖ ≤ Threshold.ε/2)
    (hv : ∀ w ∈ strip (Ico (-2) S), 7/8 ≤ u.solution.dt w / weight g u.solution.f w) :
    False := by
  have hη : Threshold.ε/2 < ε₀ :=
    (half_lt_self Threshold.positive).trans_le (Threshold.small.trans (min_le_left ..))
  have hs' : ∀ w ∈ strip (domain (-2) ↑S), ‖slope u.solution.f w‖ ≤ Threshold.ε := by
    rw [Continuation.domain_coe]
    exact fun w hw => (hs w hw).trans (half_le_self Threshold.positive.le)
  let M := Graph.size 6 g k
  let K := Sixth.C₆ 4 1 M * (1 + ‖u.solution.initial 6‖^2)
  refine u.contradiction h.local_data hr (K := Real.sqrt K)
    (by norm_num : (0:ℝ) < 7/16) hη ?_ (fun _ ht y => hs _ ⟨ht,mem_univ _⟩) ?_
  · intro t ht
    have hh : t ∈ domain (-2) ↑S := ⟨ht.1,WithTop.coe_lt_coe.mpr ht.2⟩
    exact Real.le_sqrt_of_sq_le (Sixth.bound h.continuation (h.deviation.trans he)
      le_rfl (le_refl M) u.solution hs' hh (by linarith [ht.2] : t - (-2) ≤ 4))
  · intro t ht y
    have hw : 1/2 ≤ weight g u.solution.f (t,y) :=
      weight_lower h (Graph.Φ u.solution.f (t,y)) _
    have hh := (le_div_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hw)).mp
      (hv (t,y) ⟨ht,mem_univ _⟩)
    linarith

end Curvature.Initial.Continuity.Continue
