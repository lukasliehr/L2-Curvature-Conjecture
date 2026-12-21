import Curvature.Initial.ForcedStrip.Levels.Basic

/-!
# Normal derivatives throughout the closed strip

Lemma 49.10 (`st:fe062-1:strip-level`), part (a). Compute the
connection in the original Cartesian chart. On an open extension
of the phase the regular level normal has the same spatial derivative
as the within-strip normal, including on both faces.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (field form)
open LocalLevels (Data normal lapse proj dP)
open Atlas

local notation "I" => 𝓘(ℝ,Ambient)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} {U : Set Ambient} {u : Ambient → ℝ}

namespace Levels

theorem differential_refl {x : Ambient}
    (hχ : OpenPartialHomeomorph.refl Ambient ∈ maximalAtlas I ∞ Ambient)
    (hx : x ∈ (OpenPartialHomeomorph.refl Ambient).source) (v : TangentSpace I x) :
    differential hχ hx v = (v : Ambient) := by
  change mfderiv I I (id : Ambient → Ambient) x v = _
  rw [mfderiv_id]
  rfl

namespace Extension

variable (E : Extension F g w U u) (hx : x ∈ U) (hs : x ∈ F.S w)
include E hx hs

theorem vectorD_eq {X : TangentField Ambient Ambient} {Y : Ambient → Ambient}
    (hX : SmoothOn X U) (hY : ∀ y ∈ U ∩ F.S w, X y = Y y) (v : Ambient) :
    E.data.metric.vectorDerivative X x v = F.vectorD g w Y x v := by
  let χ := OpenPartialHomeomorph.refl Ambient
  have hχ : χ ∈ maximalAtlas I ∞ Ambient := chart_mem_maximalAtlas x
  have hc (y : Ambient) : y ∈ χ.source := trivial
  have hd := (hX.contMDiffAt (E.data.open_set.mem_nhds hx)).mdifferentiableAt (by simp)
  have he : EqOn (vectorCoords χ X) Y (U ∩ F.S w) := by
    intro y hy
    change vectorCoords χ X (χ y) = _
    rw [vectorCoords_apply hχ (hc _),differential_refl]
    exact hY y hy
  have ht := derivative_eq E.data.open_set hx hs (a := vectorCoords χ X)
    (differentiableAt_vectorCoords hχ (hc x) hd) he
  have H := E.data.metric.toSmoothMetric.vectorDerivative_inChart hχ (hc x) hd v
  rw [differential_refl,differential_refl,differential_refl,Temporal.Interior.coefficients_refl,
      hY x ⟨hx,hs⟩] at H
  rw [Phase.vectorD,← ht]
  exact H

theorem vectorD_normal (v : Ambient) :
    E.data.metric.vectorDerivative (LocalLevels.normal (Local.ambient g) u) x v =
      F.vectorD g w (F.N g w) x v :=
  E.vectorD_eq hx hs E.data.smooth_normal (fun _ hy => E.normal_eq hy.1 hy.2) v

theorem alpha_eq : E.data.alpha x = F.alpha g w x := by
  change E.data.metric.vectorDerivative (LocalLevels.normal (Local.ambient g) u) x
    (LocalLevels.normal (Local.ambient g) u x) = _
  rw [E.normal_eq hx hs,E.vectorD_normal hx hs]
  rfl

theorem theta_eq (v z : Ambient) : E.data.theta x v z = F.theta g w x v z := by
  rw [E.data.theta_apply,E.proj_eq hx hs,E.proj_eq hx hs,E.vectorD_normal hx hs]
  rfl

theorem mean_eq : E.data.mean x = F.H g w x := by
  rw [PrefixLevels.frame_mean E.data x (E.positive x)]
  exact Finset.sum_congr rfl fun _ _ => E.theta_eq hx hs _ _

theorem shape_eq (v : Ambient) : E.data.shape x v = F.shape g w x v := by
  apply E.data.metric.nondegenerate x
  ext z
  rw [E.data.shape_lower,E.theta_eq hx hs]
  exact (F.shape_pair E.positive w x v z).symm

theorem thetaSq_eq (v z : Ambient) : E.data.thetaSq x v z = F.thetaSq g w x v z := by
  rw [E.data.thetaSq_apply,E.shape_eq hx hs,E.shape_eq hx hs]
  rfl

theorem normSq_eq : E.data.normSq x = F.normThetaSq g w x := by
  letI := tangent_finite I x
  let e : Fin 3 → TangentSpace I x := Continuity.frame (g x)
  let a := fun i => (Local.ambient g x (e i)).toLinearMap
  let B := (E.data.metric.flat x).symm.toLinearMap.comp (E.data.thetaSq x)
  have he : B = ∑ i, (a i).smulRight (B (e i)) := by
    apply LinearMap.ext
    intro v
    have hr : ∑ i, a i v • e i = v := Continuity.frame_resolution (E.positive x) v
    conv_lhs => rw [← hr]
    rw [map_sum,LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    rfl
  change LinearMap.trace ℝ _ B = _
  rw [he,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_smulRight]
  exact (E.data.metric.symm x (e i) (B (e i))).trans
    ((E.data.metric.sharp_apply (E.data.thetaSq x (e i)) (e i)).trans
      (E.thetaSq_eq hx hs _ _))

end Extension
end Levels

namespace Datum

variable (H : Datum T CL ε g k F) (hx : x ∈ F.S w)
include H hx

theorem theta_symm (X Y : Ambient) : F.theta g w x X Y = F.theta g w x Y X := by
  obtain ⟨U,u,hu,E⟩ := H.extension_at hx
  rw [← E.theta_eq hu hx,← E.theta_eq hu hx,E.data.theta_symm hu]

theorem vectorD_normal (X : Ambient) :
    F.vectorD g w (F.N g w) x X =
      F.shape g w x X + form (g x) X (F.N g w x) • F.alpha g w x := by
  obtain ⟨U,u,hu,E⟩ := H.extension_at hx
  rw [← E.vectorD_normal hu hx,E.data.derivative_normal hu,
    E.shape_eq hu hx,E.normal_eq hu hx,E.alpha_eq hu hx]
  rfl

theorem alpha_eq :
    F.alpha g w x = -(F.a g w x)⁻¹ • F.dP g w (F.a g w) x := by
  obtain ⟨U,u,hu,E⟩ := H.extension_at hx
  have he : EqOn (LocalLevels.lapse (Local.ambient g) u) (F.a g w) (U ∩ F.S w) :=
    fun _ hy => E.lapse_eq hy.1 hy.2
  rw [← E.alpha_eq hu hx,E.data.alpha_eq hu,E.lapse_eq hu hx,
    E.dP_eq hu hx E.data.smooth_lapse he]

end Datum
end Curvature.Initial.ForcedStrip
