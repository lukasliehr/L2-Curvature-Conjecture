import Curvature.Initial.AngularDecay.Covariant
import Curvature.Initial.ForcedStrip.Levels.Connection

/-!
# Replacing the intrinsic connection on projection fields

The Gauss formula identifies the actual leaf connection on each
closed leaf. Thus the projection derivatives can be computed in
the original axes, without choosing a variable horizontal frame.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.AngularDecay
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (times box)
open ForcedStrip (Phase Direction S2 Regular JointRegular AmbientTensor)
open Sobolev (axis)
open RicciCoordinates (Mat form field)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {F : Phase} {g k : Field} {w : Sphere} {d : Direction w}
variable {V E G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

open ForcedStrip.Levels (Extension)
open Parabolic.Graph (Data)
open LocalLevels (level)
open Manifold IsManifold
open scoped Manifold

private theorem extension (hg : Data 1 g k) (hs : S2 F) {x : Ambient} (hx : x ∈ F.S w) :
    ∃ (V : Set Ambient) (v : Ambient → ℝ), x ∈ V ∧ Extension F g w V v := by
  obtain ⟨O,v,ho,hxO,hv,he⟩ := hs.joint_u.restrict w x hx
  have hd : fderiv ℝ v x ≠ 0 := by
    rw [ForcedStrip.Levels.derivative_eq ho hxO hx
      ((hv.contDiffAt (ho.mem_nhds hxO)).differentiableAt (by simp)) he]
    exact hs.regular w x hx
  let V := O ∩ fderiv ℝ v ⁻¹' ({0}ᶜ)
  have hc := (hv.fderiv_of_isOpen ho (m := ∞) (by simp)).continuousOn
  have hopen : IsOpen V := hc.isOpen_inter_preimage ho isClosed_singleton.isOpen_compl
  refine ⟨V,v,⟨hxO,hd⟩,⟨by simp,(Local.of_radius hg).riemannian,hopen,
    (hv.mono (show V ⊆ O from inter_subset_left)).contMDiffOn,?_⟩,hg.positive,
    fun _ hy => he ⟨hy.1.1,hy.2⟩⟩
  intro y hy H
  apply hy.2
  ext a
  rw [← ForcedStrip.Levels.model_du,H,zero_apply,zero_apply]

namespace ArcChart

variable (B : ArcChart F w d)

variable (hg : Data 1 g k) (hs : S2 F)
include hg hs

theorem projected_twice {x : Ambient} (hx : x ∈ F.S w) (a : Ambient) :
    F.projection g w x (F.projection g w x a) = F.projection g w x a :=
  F.projection_fixed w hg.positive hs hx _ (F.projected_tangent w hg.positive hs hx a)

include B in
theorem tangent {x : Ambient} (hx : x ∈ F.S w) (a b : Ambient) :
    F.tangentD g w (fun z => F.projection g w z b) x a =
      F.vectorD g w (fun z => F.projection g w z b) x (F.projection g w x a) +
        F.theta g w x a b • F.N g w x := by
  obtain ⟨O,u,ho,E⟩ := extension hg hs hx
  obtain ⟨W,Z,hw,hxw,hZ,he⟩ := (B.projection hg hs b).regular.restrict w x hx
  have hU : O ∩ W ⊆ O := inter_subset_left
  have e : Extension F g w (O ∩ W) u :=
    ⟨⟨E.data.dim,E.data.metric,E.data.open_set.inter hw,E.data.smooth.mono hU,
      fun y hy => E.data.regular y hy.1⟩,E.positive,fun _ hy => E.agrees ⟨hy.1.1,hy.2⟩⟩
  let p : level (O ∩ W) u (F.u (x,w)) := ⟨x,⟨ho,hxw⟩,E.agrees ⟨ho,hx⟩⟩
  have hh := e.tangent_connection hs p hx (V := fun z => F.projection g w z b)
    (hZ.mono inter_subset_right) (fun _ hy => he ⟨hy.1.2,hy.2⟩)
    (fun _ hy => F.projected_tangent w hg.positive hs hy.1 b)
    (F.projected_tangent w hg.positive hs hx a)
  have ht : F.theta g w x (F.projection g w x a) (F.projection g w x b) =
      F.theta g w x a b := by
    rw [Phase.theta,Phase.vectorDP,projected_twice hg hs hx,projected_twice hg hs hx]
    rfl
  have ha : F.tangentD g w (fun z => F.projection g w z b) x (F.projection g w x a) =
      F.tangentD g w (fun z => F.projection g w z b) x a := by
    unfold Phase.tangentD
    rw [projected_twice hg hs hx]
  rw [← ha,← ht]
  exact (eq_sub_iff_add_eq.mp hh).symm

variable {B}

theorem Fixed.vectorPP {V : Ambient → Ambient} {c : Ambient} (hV : B.Fixed V c)
    (a b : Ambient) : B.Fixed (fun x => F.vectorPP g w V x a b) 0 := by
  have ha := (B.projection hg hs a).fixed hs
  have hb := (B.projection hg hs b).fixed hs
  have ht := (hb.vectorD hg hs ha).add
    (((B.theta hg hs a b).fixed hs).smul ((B.normal hg hs).fixed hs))
  have hh := ((hV.vectorD hg hs hb).vectorD hg hs ha).sub (hV.vectorD hg hs ht)
  refine hh.congr (fun x hx => ?_) (sub_zero _)
  rw [Phase.vectorPP,B.tangent hg hs hx]
  rfl

end ArcChart
end Curvature.Initial.AngularDecay
