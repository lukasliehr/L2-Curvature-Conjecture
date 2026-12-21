import Curvature.Initial.PrefixLevels.Phase
import Curvature.Initial.PrefixLevels.Caps

/-!
# Agreement of the ambient and graph formulas

Lemma 53.15 (`st:fe067-1:prefix-levels`).
The ambient trace is computed in the orthonormal frame of the
original graph. The lapse equation holds at both bounding leaves.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PrefixLevels
open Parabolic.Graph (Field Ambient Label Φ)
open Continuity (frame)
local notation "I" => 𝓘(ℝ,Ambient)
variable {g : Field} {O : Set Ambient} {u : Ambient → ℝ}
    (D : LocalLevels.Data (Local.ambient g) O u)

/-- The ambient trace in the same frame used by the prefix. -/
theorem frame_mean (p : Ambient) (hg : (g p).PosDef) :
    D.mean p = ∑ i, D.theta p (frame (g p) i) (frame (g p) i) := by
  letI := tangent_finite I p
  let e : Fin 3 → TangentSpace I p := frame (g p)
  let a := fun i => (Local.ambient g p (e i)).toLinearMap
  have he : D.shape p = ∑ i, (a i).smulRight (D.shape p (e i)) := by
    apply LinearMap.ext
    intro v
    have hr : ∑ i, a i v • e i = v := Continuity.frame_resolution hg v
    conv_lhs => rw [← hr]
    rw [map_sum,LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    rfl
  rw [LocalLevels.Data.mean,he,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_smulRight]
  exact (D.metric.symm p (e i) (D.shape p (e i))).trans (D.shape_lower p _ _)

end Curvature.Initial.PrefixLevels

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius

namespace Curvature.Initial.PrefixLevels
open Parabolic
open Parabolic.Graph (Field Ambient Label Φ strip speed phase)
open Continuity (box times region)
open LocalLevels (normalPart)
local notation "I" => 𝓘(ℝ,Ambient)
variable {J : Set ℝ} {f dt : Label → ℝ} {g k : Field} {w : Label}
    (h : Graph.Rising J f) (d : Local.SmoothData g k)
    {b : ℝ} (P : Continuity.Prefix b f dt)
    (hb : -1 ≤ b) (hJ : times b ⊆ J)

include h d P hb hJ

theorem theta_at (hw : w ∈ box b) (v y : Ambient) :
    (data h d).theta (Φ f w) v y = Continuity.thetaExt P.cap g f dt w v y := by
  rw [LocalLevels.Data.theta_apply,projection_at h d hJ hw,projection_at h d hJ hw,
    derivative_eq h d P hb hJ hw]
  rfl

theorem mean_at (hw : w ∈ box b) : (data h d).mean (Φ f w) = Parabolic.Graph.mean g f w := by
  rw [frame_mean (data h d) _ (d.positive _),← P.mean_eq d hw,Continuity.meanExt]
  exact Finset.sum_congr rfl fun _ _ => theta_at h d P hb hJ hw _ _

omit h P hb hJ in
theorem k_regular : Tensor.RegularOn (finBasis ℝ Ambient) ∞
    (Tensor.ofFormField (Local.ambient k)) univ := by
  rw [Tensor.regularOn_ofFormField_iff,Atlas.smoothEntries_iff_preferred]
  exact (Atlas.smoothEntries_iff_preferred _).mp (Local.entries d.tensor)

omit h d P hb in
theorem contains : region b f ⊆ Graph.image J f := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z,⟨hJ hz.1,trivial⟩,rfl⟩

theorem phase_prefix
    (he : ∀ z ∈ box b, Parabolic.Graph.mean g f z - RicciCoordinates.form (k (Φ f z))
      (Parabolic.Graph.normal g f z) (Parabolic.Graph.normal g f z) = 1 - Continuity.a g f dt z)
    (s : ℝ) (x : LocalLevels.level (Graph.image J f) (phase 0 J f) s)
    (hx : x.val ∈ region b f) :
    (data h d).phaseOperator s (LocalLevels.lapse (Local.ambient g) (phase 0 J f)) x =
      (data h d).phaseSource (Local.ambient k) x.val := by
  have hp := contains (f := f) hJ
  have hh : ∀ r ∈ region b f, (data h d).mean r -
      normalPart (Local.ambient g) (Local.ambient k) (phase 0 J f) r =
      1 - LocalLevels.lapse (Local.ambient g) (phase 0 J f) r := by
    rintro _ ⟨z,hz,rfl⟩
    rw [mean_at h d P hb hJ hz,normalPart,normal_eq h d (show z ∈ strip J from
      ⟨hJ hz.1,trivial⟩),lapse_at h d P hb hJ hz]
    exact he z hz
  exact (phase_at P (data h d) (by linarith) hp
    (Optical.regular_mono (k_regular d) (subset_univ _)) hh s x hx).2

end Curvature.Initial.PrefixLevels
