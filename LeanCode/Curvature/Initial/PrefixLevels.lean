import Curvature.Initial.PrefixLevels.Acceleration
import Curvature.Initial.PrefixLevels.Agreement
import Curvature.Initial.PrefixLevels.Metric

/-!
# Regular level geometry on closed graph prefixes

Lemma 53.15 (`st:fe067-1:prefix-levels`).
All open geometry uses an arbitrary smooth increasing extension.
The phase relation on the prefix is used in phase_prefix.
The connection is computed in an actual chart of the leaf.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PrefixLevels
open Parabolic
open Parabolic.Graph (Field Ambient Label Plane Φ strip phase)
open Continuity (times box region)
open Atlas
local notation "I" => 𝓘(ℝ,Ambient)
local notation "P" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {J : Set ℝ} {f dt : Label → ℝ} {g k : Field} {s b : ℝ}
    (h : Graph.Rising J f) (d : Local.SmoothData g k)
    (hp : Continuity.Prefix b f dt) (hb : -1 ≤ b) (hJ : times b ⊆ J)

include h d in
theorem leaf_geometry (hs : s ∈ J) :
    let D := data h d
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    let χ := leafChart h D.split hs
    let F := fun y => RicciCoordinates.form (Parabolic.Graph.metric g f (s,y))
    coefficients χ (D.gamma s) = F ∧
    ∀ x : level J f s,
      D.gaussCurvature s x = Continuity.gauss g f (s,χ x) ∧
      ∀ X Y : TangentField Plane (level J f s),
      MDifferentiableAt P (P).tangent (T% Y) x →
      vectorCoords χ ((D.riemannian s).toSmoothMetric.cov X Y) (χ x) =
        Chart.vectorDeriv (Chart.christoffel F) (vectorCoords χ X) (vectorCoords χ Y) (χ x) := by
  let D := data h d
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  let χ := leafChart h D.split hs
  have ha := leaf_atlas h D.split d hs
  have ht := leaf_target h D.split hs
  have hi := leaf_inverse h D.split hs
  have he := coefficients_eq h hs D χ ha ht hi
  refine ⟨he,fun x => ?_⟩
  have hx : x ∈ χ.source := by rw [leaf_source]; trivial
  refine ⟨gauss_eq h hs D χ ha ht hi x hx,fun X Y hy => ?_⟩
  exact ((D.riemannian s).toSmoothMetric.cov_inChart ha hx hy X).trans
    (by rw [he])

include h hJ in
theorem interior_eq :
    Graph.image (Ioo (-2:ℝ) b) f =
      Graph.image J f ∩ phase 0 J f ⁻¹' Ioo (-2:ℝ) b := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    have hm : w ∈ strip J := ⟨hJ (Ioo_subset_Icc_self hw.1),hw.2⟩
    refine ⟨⟨w,hm,rfl⟩,?_⟩
    rw [mem_preimage,h.time.phase_apply h.positive 0 hm,zero_add]
    exact hw.1
  rintro ⟨⟨w,hw,rfl⟩,ht⟩
  rw [mem_preimage,h.time.phase_apply h.positive 0 hw,zero_add] at ht
  exact ⟨w,⟨ht,hw.2⟩,rfl⟩

include h hJ d in
theorem interior_data :
    LocalLevels.Data (Local.ambient g) (Graph.image (Ioo (-2:ℝ) b) f) (phase 0 J f) := by
  have hi : Graph.Rising (Ioo (-2:ℝ) b) f :=
    ⟨isOpen_Ioo,ordConnected_Ioo,h.smooth.mono (prod_mono
      (Ioo_subset_Icc_self.trans hJ) Subset.rfl),fun _ hw =>
        h.positive _ ⟨hJ (Ioo_subset_Icc_self hw.1),hw.2⟩⟩
  have hm : Graph.image (Ioo (-2:ℝ) b) f ⊆ Graph.image J f := by
    rw [interior_eq h hJ]
    exact inter_subset_left
  exact ⟨(data h d).dim,d.riemannian,hi.open_image,(data h d).smooth.mono hm,
    fun _ hx => (data h d).regular _ (hm hx)⟩

include h d hp hb hJ in
theorem acceleration (ha : ∀ w ∈ box b, 3/4 ≤ Continuity.a g f dt w)
    (w : Label) (hw : w ∈ box b) :
    let D := data h d
    let x := Φ f w
    let a := LocalLevels.lapse (Local.ambient g) (phase 0 J f)
    let v := mvfderiv I a x - LocalLevels.q (Local.ambient g) (phase 0 J f) x •
      LocalLevels.Data.normalFlat (g := Local.ambient g) (u := phase 0 J f) x
    (D.metric.flat x).symm v.toLinearMap = LocalLevels.dP (Local.ambient g) (phase 0 J f) a x ∧
    D.alpha x = -(a x)⁻¹ • (D.metric.flat x).symm v.toLinearMap ∧
    Real.sqrt (Local.ambient g x (D.alpha x) (D.alpha x)) ≤
      (4/3) * LocalLevels.Data.NormalDerivatives.da (Local.ambient g) (phase 0 J f) x :=
  (data h d).prefix_acceleration (p := Φ f w) ⟨w,⟨hJ hw.1,trivial⟩,rfl⟩
    ((ha w hw).trans_eq (lapse_at h d hp hb hJ hw).symm)

end Curvature.Initial.PrefixLevels
