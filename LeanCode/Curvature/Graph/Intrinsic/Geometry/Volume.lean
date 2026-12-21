import Curvature.Graph.Intrinsic.Geometry.Ball
import Curvature.Graph.Intrinsic.Geometry.Control

/-!
# The volume-radius lower bound in the working cover

The margin is r/4 on the selected balls and one on the exterior.
Use the same small radius on both kinds of charts for every member
and every graph time.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Graph.Intrinsic.Geometry
open WaveAtlas (Layout Selection CollarParameters)
open Labels (Index label working extended)
open Harmonic (volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]

variable {p : CollarParameters} {E : Layout Y p.r p.R p.N} (S : Selection p E)
    {K s : ℝ}

theorem buffer (i : Index S) {x : X} (hx : x ∈ working S i) (hs : s ∈ Ioc (0:ℝ) 1) :
    ball x (scale p.r K * s) ⊆ extended S i := by
  intro z hz
  have he : ‖z-x‖ < p.r/32 :=
    (mem_ball_iff_norm.mp hz).trans_le ((mul_le_mul_of_nonneg_right
      (min_le_left _ _) hs.1.le).trans (mul_le_of_le_one_right
        (by linarith [p.r_mem.1] : 0 ≤ p.r/32) hs.2))
  cases i with
  | none =>
    change 3*p.R' < ‖x‖ at hx
    change 3*p.R'-1 < ‖z‖
    rw [norm_sub_rev] at he
    linarith [norm_sub_norm_le x z,p.r_mem.2]
  | some i =>
    have hv : ‖x‖ < p.r := mem_ball_zero_iff.mp hx
    exact mem_ball_zero_iff.mpr (by linarith [norm_sub_norm_le z x,p.r_mem.1])

variable [IsManifold I ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {g : BilinearField I Y} (hg : IsRiemannian I g)

theorem volume_lower (hK : 1 ≤ K) (hc : Control S g K) :
    ENNReal.ofReal (lower p.r K) ≤ volumeRadius hg 1 := by
  refine (volumeRadius.ofReal_le_iff hg
    (lower_pos p.r_mem.1 (zero_lt_one.trans_le hK)).le).mpr fun y s hs => ?_
  obtain ⟨i,hy,hx⟩ := mem_iUnion.mp ((Labels.cover S).symm.subset (mem_univ y))
  have hs' := buffer S (K := K) i (x := label S i y) hx hs
  exact chart_ball hg (Labels.label_atlas S i) hy p.r_mem.1 hK hs.1
    (hs'.trans (Labels.extended_target S i)) (fun x hx' => hc i x (hs' hx'))

end Curvature.Graph.Intrinsic.Geometry
