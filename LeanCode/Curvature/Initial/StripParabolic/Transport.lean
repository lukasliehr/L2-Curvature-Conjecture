import Curvature.Initial.StripParabolic.Graph
import Curvature.Initial.ForcedStrip.Variation
import Curvature.Initial.ForcedStrip.Geometry

/-!
# Transport to the angular strip

Identify the pullback of the normal derivative and the leaf
Laplacian with the actual operators of the angular setting.
Only a single member of the family is matched to the trial graph.
All differential comparisons are made within the closed sets.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.StripParabolic
open Parabolic.Graph (Plane Label)
open Sobolev (Hs L2Class axis)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Measurable (testMap)
open PlanarMultipliers (Core)
open Horizontal.FourierDerivative (part)
open Continuity (times box)

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Frobenius
open Parabolic.Graph (Field metric slope normal horizontal Φ)
open IncomingCoefficients (B)
open Continuity (rho a)
open MeasurableScale (Data jet)

open Local (rotate)
open ForcedStrip (Phase S2)
open Angular (Sphere)
open RicciCoordinates (form Mat)
open Parabolic.Graph (Ambient)


namespace Transport
variable {F : Phase} {w : Sphere} {g : Field} {f dt : Label → ℝ}
    (h : GraphMeasures.Data 2 (rotate (F.Q w) g) f dt)
    (hp : Continuity.Prefix 2 f dt)
    (he : EqOn (F.f w) f (box 2))
    (hf : S2 F) (hg : ∀ x, (g x).PosDef) {z : Label} (hz : z ∈ box 2)

include he in
theorem position (hz : z ∈ box 2) :
    F.X w z = euclideanOperator (F.Q w) (Φ f z) := by
  rw [Phase.X,Φ,Φ,he hz]

include hp he hz in
theorem pull {φ : Ambient → ℝ} (hd : DifferentiableWithinAt ℝ φ (F.S w) (F.X w z))
    (v : Ambient) :
    Continuity.cartesian 2 f dt (φ ∘ F.X w) v z =
      fderivWithin ℝ φ (F.S w) (F.X w z) (euclideanOperator (F.Q w) v) := by
  have hc := (hp.graph_smooth.differentiableOn (by simp) _ (Continuity.box_mono hp.le_cap hz))
    |>.hasFDerivWithinAt
  have hX := (euclideanOperator (F.Q w)).hasFDerivAt.comp_hasFDerivWithinAt z
    (hc.mono (Continuity.box_mono hp.le_cap))
  have hh : HasFDerivWithinAt (F.X w)
      ((euclideanOperator (F.Q w)).comp (fderivWithin ℝ (Φ f) (box hp.cap) z))
      (box 2) z := hX.congr (fun _ hw => position he hw) (position he hz)
  have hc' := hd.hasFDerivWithinAt.comp z hh (fun _ hw => F.mem w hw)
  rw [Continuity.cartesian,hc'.fderivWithin (Continuity.box_unique (by norm_num) _ hz),
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hp.inverse_direction hz]

include hp he hf hz in
theorem du (v : Ambient) :
    F.du w (F.X w z) (euclideanOperator (F.Q w) v) = (Continuity.direction f dt z v).1 := by
  have hd := (hf.smooth_u w).differentiableOn (by simp) _ (F.mem w hz)
  have hu : EqOn ((fun x => F.u (x,w)) ∘ F.X w) Prod.fst (box 2) :=
    fun _ hw => F.u_X w hw
  rw [Phase.du,← pull hp he hz hd,Continuity.cartesian,fderivWithin_congr hu (hu hz),
    hasFDerivAt_fst.hasFDerivWithinAt.fderivWithin (Continuity.box_unique (by norm_num) _ hz)]
  rfl

include h hp he hf hg hz in
theorem normal_lapse :
    F.a g w (F.X w z) = a (rotate (F.Q w) g) f dt z ∧
    F.N g w (F.X w z) =
      euclideanOperator (F.Q w) (Parabolic.Graph.normal (rotate (F.Q w) g) f z) := by
  let G := rotate (F.Q w) g
  let x := F.X w z
  let l := a G f dt z
  let n := Parabolic.Graph.normal G f z
  have hl : 0 < l := lapse_pos h hz
  have hy : x ∈ F.S w := F.mem w hz
  have ha := hf.a_pos hg w hy
  have hn : euclideanOperator (F.Q w) n = l • F.gradient g w x := by
    apply (RicciCoordinates.form_invertible (hg x).det_pos.ne').injective
    ext1 v
    obtain ⟨v,rfl⟩ := (Local.iso (F.orthogonal w)).surjective v
    rw [Local.iso_apply,map_smul,smul_apply,smul_eq_mul,hf.musical hg w hy]
    change form (g (F.X w z)) _ _ = l * F.du w (F.X w z) _
    rw [du hp he hf hz,position he hz,← Local.form_rotate]
    change form (G (Φ f z)) (Parabolic.Graph.N _ _) _ = _
    rw [Parabolic.Graph.form_N (h.definite _),Continuity.direction]
    have ht := h.positive z hz
    have hw := Parabolic.Graph.W_pos (h.definite (Φ f z)) (slope f z)
    change _ = (dt z / Parabolic.Graph.W _ _) * (_ * _)
    unfold G
    field_simp
  have hu : form (g x) (euclideanOperator (F.Q w) n) (euclideanOperator (F.Q w) n) = 1 := by
    unfold x
    rw [position he hz,← Local.form_rotate]
    exact Parabolic.Graph.form_N_self (h.definite _) _
  have hx := hf.unit hg w hy
  rw [hn,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul] at hu
  rw [Phase.N,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul] at hx
  have hla : F.a g w x = l := by
    rw [← mul_assoc] at hu hx
    apply (sq_eq_sq₀ ha.le hl.le).mp
    rw [sq,sq]
    exact mul_right_cancel₀ (hf.gradient_pos hg w hy).ne' (hx.trans hu.symm)
  exact ⟨hla,by change F.a g w x • F.gradient g w x = _; rw [hla]; exact hn.symm⟩

end Transport

end Curvature.Initial.StripParabolic
