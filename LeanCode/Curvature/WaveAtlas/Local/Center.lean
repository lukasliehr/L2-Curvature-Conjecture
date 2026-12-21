import Curvature.WaveAtlas.Local.Agreement
import Curvature.WaveAtlas.Local.Speed

/-!
# Comparing two pullbacks at the center

All three radii in `st:fd203-3:local` are fixed independently
of the point. Agreement on the cap supplies the initial jet in
the shrinking-domain uniqueness theorem.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas
open Harmonic (X)
open Einstein (point spacetime spacePart metric Sym)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)

namespace Local
open Sobolev (axis)
open Einstein.NormalFlow (slab box)
open Einstein.CanonicalData (Field sliceIn)
open Einstein.Cap.Normal (pulled)

theorem center {Λ T J r : ℝ} {Ω Ω' U : Set X} {h k h' k' : Field}
    {G G' : Einstein.X → Sym 4} {P : Patch Λ T J Ω h k G} {P' : Patch Λ T J Ω' h' k' G'}
    (A : Label P U) (B : Label P' U) (hr : 0 < r)
    (hu : U = ball (0:X) (2*radius r Λ))
    (hl : ∀ x ∈ U, ∀ v, Λ⁻¹ * ‖v‖ ^ 2 ≤ A.spatialMetric (0,x) v v)
    (hh : ∀ x ∈ U, A.spatialMetric (0,x) = B.spatialMetric (0,x) ∧
      NormalFoliation.k A.n A.productMetric (0,x) = NormalFoliation.k B.n B.productMetric (0,x))
    {t : ℝ} (ht : |t| < width r Λ T J) :
    A.g (point t 0) = B.g (point t 0) := by
  let d := radius r Λ
  let C := speed Λ T J
  let D := C + 1
  let a := width r Λ T J
  have hd : 0 < d := radius_pos hr P.lambda
  have hC : 0 < C := speed_pos P.lambda _ _
  have hD : 0 < D := by unfold D; positivity
  have hs : closedBall (0:X) d ⊆ U := (closedBall_subset_ball (show d < 2*d by linarith)).trans hu.ge
  have ha : 0 < a := lt_min (half_pos P.time.1) (div_pos hd (mul_pos (by norm_num) hD))
  have he : a < min T (d/D) := by
    refine lt_min ((min_le_left _ _).trans_lt (half_lt_self P.time.1)) ?_
    exact lt_of_le_of_lt (min_le_right _ _) (div_lt_div_of_pos_left hd hD (by linarith))
  obtain ⟨hv,hj⟩ := A.normal_metric.initial_jets B.normal_metric P.time.1 A.open_base hs
    (fun _ hx => A.initial_lapse hx) (fun _ hx => B.initial_lapse hx) (by
      intro x hx
      ext i j
      rw [A.spatial_value,B.spatial_value,(hh x hx).1]) (by
      intro x hx
      ext i j
      rw [A.spatial_jet hx,B.spatial_jet hx,(hh x hx).2])
  apply Transition.transition A.open_base hs hd P.time.1 A.normal_metric B.normal_metric hv hj
    (A.speed_bound hl) hC (show C < D by unfold D; linarith) ha he t ht.le 0
  rw [norm_zero,sub_nonneg,mul_comm]
  exact ((lt_div_iff₀ hD).mp (ht.trans (lt_min_iff.mp he).2)).le

end Local
end Curvature.WaveAtlas
