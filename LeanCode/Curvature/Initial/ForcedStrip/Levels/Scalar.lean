import Curvature.Initial.ForcedStrip.Levels.Hessian

/-!
# Scalar identities on both closed faces

Lemma 49.10 (`st:fe062-1:strip-level`), part (b). A test scalar has
a local smooth extension through the cap. The phase and scalar are
extended on a common neighbourhood, and neither extension is
differentiated outside the overlap to compute a strip derivative.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (field form)
open LocalLevels (Data level normalAction dP)
open Atlas

local notation "I" => 𝓘(ℝ,Ambient)
local notation "P" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} {U : Set Ambient} {u f b : Ambient → ℝ} {s : ℝ}

namespace Levels.Extension

variable (E : Extension F g w U u) (h : S2 F) (p : level U u s) (hs : p.val ∈ F.S w)
    (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U) (he : EqOn f b (U ∩ F.S w))

include E h hs hf he

theorem leafLaplace_eq : E.data.leafLaplace s f p = F.laplaceP g w b p.val := by
  letI := (E.data.embedded s).charted
  obtain ⟨χ,hχ,hp,hc,hi⟩ := E.leaf_chart h p hs
  have hu : F.u (p.val,w) = s := (E.agrees ⟨p.property.1,hs⟩).symm.trans p.property.2
  have ht : s ∈ Continuity.times 2 := hu ▸ (F.labels_mem w hs).1
  rw [leaf_laplace E.data hχ hp hi ht hf he,hc,Phase.laplaceP,hu]

theorem phaseOperator_eq : E.data.phaseOperator s f p = F.L g w b p.val := by
  rw [LocalLevels.Data.phaseOperator,E.normalAction_eq p.property.1 hs hf he,
    E.lapse_eq p.property.1 hs,E.leafLaplace_eq h p hs hf he]
  rfl

theorem leafHessian_eq :
    letI := (E.data.embedded s).charted
    ∀ v z : TangentSpace P p,
      Tensor.evaluate Fin.elim0 ![v,z] (E.data.leafHessian s f p) =
        F.hessianP g w b p.val (E.data.incl s p v) (E.data.incl s p z) := by
  letI := (E.data.embedded s).charted
  obtain ⟨χ,hχ,hp,hc,hi⟩ := E.leaf_chart h p hs
  have hu : F.u (p.val,w) = s := (E.agrees ⟨p.property.1,hs⟩).symm.trans p.property.2
  have ht : s ∈ Continuity.times 2 := hu ▸ (F.labels_mem w hs).1
  intro v z
  have hv (r : TangentSpace P p) :
      F.foot w (F.projection g w p.val (E.data.incl s p r)) = Atlas.differential hχ hp r := by
    rw [← E.proj_eq p.property.1 hs,E.data.proj_incl]
    obtain ⟨y,rfl⟩ := (Atlas.differential hχ hp).symm.surjective r
    rw [leaf_vectors E.data hχ hp hi,F.foot_push w ht,ContinuousLinearEquiv.apply_symm_apply]
  rw [leaf_hessian E.data hχ hp hi ht hf he,Phase.hessianP,hv,hv,hu,hc]

theorem laplaceP_eq :
    F.laplaceP g w b p.val =
      F.laplace g w b p.val - F.hessian g w b p.val (F.N g w p.val) (F.N g w p.val) -
        F.H g w p.val * F.nScalar g w b p.val := by
  have hx := p.property.1
  rw [← E.leafLaplace_eq h p hs hf he,E.data.leaf_laplace s hf p,
    E.laplace_eq hx hs hf he,E.hessian_eq hx hs hf he,E.normal_eq hx hs,
    E.mean_eq hx hs,E.normalAction_eq hx hs hf he]

theorem hessian_tangent {v z : Ambient} (hv : F.du w p.val v = 0)
    (hz : F.du w p.val z = 0) :
    F.hessian g w b p.val v z =
      F.hessianP g w b p.val v z + F.theta g w p.val v z * F.nScalar g w b p.val := by
  letI := (E.data.embedded s).charted
  have hx := p.property.1
  have ht (r : Ambient) : mvfderiv I u p.val r = F.du w p.val r :=
    E.differential hx hs E.data.smooth E.agrees _
  obtain ⟨V,rfl⟩ := (E.data.tangent_iff s p v).mpr ((ht _).trans hv)
  obtain ⟨Z,rfl⟩ := (E.data.tangent_iff s p z).mpr ((ht _).trans hz)
  have heq := E.data.hessian_tangent s hf p V Z
  rw [E.hessian_eq hx hs hf he,E.leafHessian_eq h p hs hf he,
    E.theta_eq hx hs,E.normalAction_eq hx hs hf he] at heq
  exact heq

omit h hs in
theorem hessian_mixed (hx : x ∈ U) (hm : x ∈ F.S w) {v : Ambient}
    (hv : F.du w x v = 0) :
    F.hessian g w b x (F.N g w x) v =
      fderivWithin ℝ (F.nScalar g w b) (F.S w) x v - F.theta g w x v (F.dP g w b x) := by
  have hv' : mvfderiv I u x v = 0 :=
    (E.differential hx hm E.data.smooth E.agrees v).trans hv
  have hn : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (normalAction (Local.ambient g) u f) U :=
    Optical.smooth_action E.data.metric.toSmoothMetric E.data.open_set E.data.smooth_normal hf
  have heq := E.data.hessian_mixed hf hx hv'
  rw [E.hessian_eq hx hm hf he,E.normal_eq hx hm,E.theta_eq hx hm,E.dP_eq hx hm hf he,
    E.differential hx hm hn (b := F.nScalar g w b)
      (fun _ hy => E.normalAction_eq hy.1 hy.2 hf he)] at heq
  exact heq

omit h hs in
theorem hessian_normal (hx : x ∈ U) (hm : x ∈ F.S w) :
    F.hessian g w b x (F.N g w x) (F.N g w x) =
      F.nScalar g w (F.nScalar g w b) x +
        (F.a g w x)⁻¹ * form (g x) (F.dP g w (F.a g w) x) (F.dP g w b x) := by
  have hn : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (normalAction (Local.ambient g) u f) U :=
    Optical.smooth_action E.data.metric.toSmoothMetric E.data.open_set E.data.smooth_normal hf
  have heq := E.data.hessian_normal hf hx
  rw [E.hessian_eq hx hm hf he,E.normal_eq hx hm,E.dP_eq hx hm hf he,E.lapse_eq hx hm,
    E.dP_eq hx hm E.data.smooth_lapse (b := F.a g w) (fun _ hy => E.lapse_eq hy.1 hy.2),
    E.normalAction_eq hx hm hn (b := F.nScalar g w b)
      (fun _ hy => E.normalAction_eq hy.1 hy.2 hf he)] at heq
  exact heq

end Levels.Extension
namespace Datum

variable (H : Datum T CL ε g k F)
include H

theorem open_extension (ho : IsOpen U) (hu : U ⊆ F.inside w) :
    Levels.Extension F g w U (fun y => F.u (y,w)) :=
  ⟨H.levels ho hu,H.ambient.data.positive,fun _ _ => rfl⟩

theorem scalar_extension (hx : x ∈ F.S w) (hb : Regular (F.S w) b) :
    ∃ (V : Set Ambient) (v a : Ambient → ℝ), x ∈ V ∧ Levels.Extension F g w V v ∧
      ContMDiffOn I 𝓘(ℝ,ℝ) ∞ a V ∧ EqOn a b (V ∩ F.S w) := by
  obtain ⟨O,u,ho,E⟩ := H.extension_at hx
  obtain ⟨W,a,hw,hxw,ha,he⟩ := hb x hx
  have hU : O ∩ W ⊆ O := inter_subset_left
  exact ⟨O ∩ W,u,a,⟨ho,hxw⟩,
    ⟨⟨E.data.dim,E.data.metric,E.data.open_set.inter hw,E.data.smooth.mono hU,
      fun y hy => E.data.regular y hy.1⟩,E.positive,fun _ hy => E.agrees ⟨hy.1.1,hy.2⟩⟩,
    ha.contMDiffOn.mono inter_subset_right,fun _ hy => he ⟨hy.1.2,hy.2⟩⟩

variable (hx : x ∈ F.S w) (hb : Regular (F.S w) b)
include hx hb

theorem laplaceP_eq :
    F.laplaceP g w b x =
      F.laplace g w b x - F.hessian g w b x (F.N g w x) (F.N g w x) -
        F.H g w x * F.nScalar g w b x := by
  obtain ⟨U,u,f,hu,E,hf,he⟩ := H.scalar_extension hx hb
  exact E.laplaceP_eq H.inverse (s := u x) ⟨x,hu,rfl⟩ hx hf he

theorem hessian_tangent {v z : Ambient} (hv : F.du w x v = 0) (hz : F.du w x z = 0) :
    F.hessian g w b x v z = F.hessianP g w b x v z + F.theta g w x v z * F.nScalar g w b x := by
  obtain ⟨U,u,f,hu,E,hf,he⟩ := H.scalar_extension hx hb
  exact E.hessian_tangent H.inverse (s := u x) ⟨x,hu,rfl⟩ hx hf he hv hz

theorem hessian_mixed {v : Ambient} (hv : F.du w x v = 0) :
    F.hessian g w b x (F.N g w x) v =
      fderivWithin ℝ (F.nScalar g w b) (F.S w) x v - F.theta g w x v (F.dP g w b x) := by
  obtain ⟨U,u,f,hu,E,hf,he⟩ := H.scalar_extension hx hb
  exact E.hessian_mixed hf he hu hx hv

theorem hessian_normal :
    F.hessian g w b x (F.N g w x) (F.N g w x) =
      F.nScalar g w (F.nScalar g w b) x +
        (F.a g w x)⁻¹ * form (g x) (F.dP g w (F.a g w) x) (F.dP g w b x) := by
  obtain ⟨U,u,f,hu,E,hf,he⟩ := H.scalar_extension hx hb
  exact E.hessian_normal hf he hu hx

end Datum
end Curvature.Initial.ForcedStrip
