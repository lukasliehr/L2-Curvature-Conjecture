import Curvature.Initial.GraphExtension
import Curvature.Initial.Local.Phase
import Curvature.Initial.LevelData

/-!
# The inverse time as a regular level function

Lemma 53.15 (`st:fe067-1:prefix-levels`).
Compare the lapse, projection, normal and first derivatives on
the entire prefix using its own upper cap.
-/

open Filter Set Manifold
open scoped Topology Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Manifold
noncomputable section

namespace Curvature.Initial.PrefixLevels
open Parabolic
open Parabolic.Graph (Field Ambient Label Φ strip speed phase metricGradient)

local notation "I" => 𝓘(ℝ,Ambient)
variable {J : Set ℝ} {f : Label → ℝ} {g k : Field} {w : Label}
    (h : Graph.Rising J f) (d : Local.SmoothData g k)

private theorem model_du (u : Ambient → ℝ) (x v : Ambient) :
    mvfderiv I u x v = fderiv ℝ u x v := by
  rw [mvfderiv,mfderiv_eq_fderiv]
  rfl

include h d

theorem data :
    LocalLevels.Data (Local.ambient g) (Graph.image J f) (phase 0 J f) := by
  refine ⟨?_,d.riemannian,h.open_image,(h.smooth_phase 0).contMDiffOn,?_⟩
  · simp
  intro x hx he
  apply h.phase_regular 0 hx
  ext v
  rw [← model_du,he,zero_apply,zero_apply]

theorem gradient_eq (hw : w ∈ strip J) :
    gradient I (Local.ambient g) (phase 0 J f) (Φ f w) =
      metricGradient g (phase 0 J f) (Φ f w) := by
  apply d.riemannian.nondegenerate (Φ f w)
  ext v
  rw [d.riemannian.gradient_pairing,model_du]
  exact (h.musical 0 d.positive hw v).symm

theorem lapse_eq (hw : w ∈ strip J) :
    LocalLevels.lapse (Local.ambient g) (phase 0 J f) (Φ f w) =
      Graph.lapse g J f (speed f) (Φ f w) := by
  rw [LocalLevels.lapse,gradient_eq h d hw]
  exact (h.lapse_length 0 d.positive hw).symm

theorem normal_eq (hw : w ∈ strip J) :
    LocalLevels.normal (Local.ambient g) (phase 0 J f) (Φ f w) = Parabolic.Graph.normal g f w := by
  rw [LocalLevels.normal,lapse_eq h d hw,gradient_eq h d hw]
  exact h.normal_phase 0 d.positive hw

variable {b : ℝ} {dt : Label → ℝ} (P : Continuity.Prefix b f dt)
    (hb : -1 ≤ b) (hJ : Continuity.times b ⊆ J)

include hJ

theorem projection_at (hw : w ∈ Continuity.box b) (v : Ambient) :
    LocalLevels.proj (Local.ambient g) (phase 0 J f) (Φ f w) v =
      Continuity.projection g f w v := by
  have hw' : w ∈ strip J := ⟨hJ hw.1,trivial⟩
  rw [LocalLevels.proj_apply,normal_eq h d hw']
  rfl

include P hb

theorem lapse_at (hw : w ∈ Continuity.box b) :
    LocalLevels.lapse (Local.ambient g) (phase 0 J f) (Φ f w) = Continuity.a g f dt w := by
  have hw' : w ∈ strip J := ⟨hJ hw.1,trivial⟩
  have hu := uniqueDiffOn_Icc (show (-2:ℝ) < b by linarith) w.1 hw.1
  have hs : speed f w = dt w :=
    (((h.time.derivative w.1 (hJ hw.1) w.2).mono hJ).derivWithin hu).symm.trans
      ((P.time.derivative w.1 hw.1 w.2).derivWithin hu)
  rw [lapse_eq h d hw',h.lapse_value g hw',hs]
  rfl

theorem q_at (hw : w ∈ Continuity.box b) :
    LocalLevels.q (Local.ambient g) (phase 0 J f) (Φ f w) = Continuity.Na P.cap g f dt w := by
  have hw' : w ∈ strip J := ⟨hJ hw.1,trivial⟩
  have hx : Φ f w ∈ Graph.image J f := ⟨w,hw',rfl⟩
  have ha := ((data h d).smooth_lapse.contMDiffAt
    (h.open_image.mem_nhds hx)).mdifferentiableAt (by simp)
  have he : EqOn (Continuity.a g f dt)
      (LocalLevels.lapse (Local.ambient g) (phase 0 J f) ∘ Φ f) (Continuity.box b) :=
    fun _ hz => (lapse_at h d P hb hJ hz).symm
  have hs := (P.smooth_a d.metric d.positive).differentiableOn (by simp) w
    (Continuity.box_mono P.le_cap hw)
  rw [LocalLevels.q,LocalLevels.normalAction,act,normal_eq h d hw',model_du,Continuity.Na]
  exact (P.cartesian_eq hw _ ha.differentiableAt he (by linarith) hs).symm

end Curvature.Initial.PrefixLevels

namespace Curvature.Initial.PrefixLevels
open Parabolic
open Parabolic.Graph (Field Ambient Label Φ strip speed phase metricGradient)
local notation "I" => 𝓘(ℝ,Ambient)
variable {J : Set ℝ} {f : Label → ℝ} {g k : Field} {w : Label} (h : Graph.Rising J f) (d : Local.SmoothData g k)
include h d
open Atlas IsManifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem derivative_eq {b : ℝ} {dt : Label → ℝ} (P : Continuity.Prefix b f dt)
    (hb : -1 ≤ b) (hJ : Continuity.times b ⊆ J) (hw : w ∈ Continuity.box b)
    (v : Ambient) :
    (data h d).metric.vectorDerivative
      (LocalLevels.normal (Local.ambient g) (phase 0 J f)) (Φ f w) v =
    Continuity.covVector P.cap g f dt (Parabolic.Graph.normal g f) w v := by
  let X := LocalLevels.normal (Local.ambient g) (phase 0 J f)
  let χ := OpenPartialHomeomorph.refl Ambient
  have hχ : χ ∈ maximalAtlas I ∞ Ambient := chart_mem_maximalAtlas (Φ f w)
  have hc (x : Ambient) : x ∈ χ.source := trivial
  have hid {x : Ambient} (r : TangentSpace I x) :
      differential hχ (hc x) r = (r : Ambient) := by
    change mfderiv I I (id : Ambient → Ambient) x r = _
    rw [mfderiv_id]
    rfl
  have hsub : Continuity.box b ⊆ strip J := prod_mono hJ Subset.rfl
  have hm : Φ f w ∈ Graph.image J f := ⟨w,hsub hw,rfl⟩
  have hd := ((data h d).smooth_normal.contMDiffAt
    (h.open_image.mem_nhds hm)).mdifferentiableAt (by simp)
  have he : EqOn (Parabolic.Graph.normal g f) (vectorCoords χ X ∘ Φ f) (Continuity.box b) := by
    intro z hz
    change Parabolic.Graph.normal g f z = vectorCoords χ X (χ (Φ f z))
    rw [vectorCoords_apply hχ (hc _),hid]
    exact (normal_eq h d (hsub hz)).symm
  have ht := P.cartesian_eq hw v (differentiableAt_vectorCoords hχ (hc (Φ f w)) hd) he
    (by linarith) ((P.smooth_normal d.metric d.positive).differentiableOn (by simp) w
      (Continuity.box_mono P.le_cap hw))
  have H := (data h d).metric.toSmoothMetric.vectorDerivative_inChart hχ (hc (Φ f w)) hd v
  rw [hid,hid,hid,Temporal.Interior.coefficients_refl] at H
  rw [Continuity.covVector,ht,Continuity.christ,
    Parabolic.Graph.connection_eq_christoffel d.patch.metric₂ d.metric.contDiffOn (mem_univ _),
    ← normal_eq h d (hsub hw)]
  exact H

end Curvature.Initial.PrefixLevels
