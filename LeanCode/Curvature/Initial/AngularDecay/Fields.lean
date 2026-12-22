import Curvature.Initial.AngularDecay.Axes
import Curvature.Initial.ForcedStrip.Cap.Regular

/-!
# Fields with limits in the original axes

A fixed field can be represented by a family agreeing with it at
angle zero on the interior. This permits spatial differentiation
of angular derivatives without choosing an angular extension of
a field on a cap.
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

namespace ArcChart

variable (B : ArcChart F w d)

structure Fixed (A : Ambient → V) (x : V) : Prop where
  smooth : ContDiffOn ℝ ∞ A (F.S w)
  witness : ∃ (u : Room → V) (a : ℝ → V), B.Smooth u ∧ B.Limit u a ∧
    a 0 = x ∧ ∀ y ∈ F.inside w, A y = u (y,0)

structure Joint (A : Sphere → Ambient → V) (a : ℝ → V) : Prop where
  regular : JointRegular F A
  limit : B.Limit (lift d A) a

variable {B} {a : ℝ → V} {b : ℝ → E}
variable {A : Ambient → V} {C : Ambient → E} {x : V} {y : E}

namespace Fixed

theorem congr (h : B.Fixed A x) {A' : Ambient → V} {x' : V} (he : EqOn A' A (F.S w))
    (hx : x = x') : B.Fixed A' x' := by
  obtain ⟨u,a,hu,hl,ha,he'⟩ := h.witness
  exact ⟨h.smooth.congr he,u,a,hu,hl,ha.trans hx,fun y hy => (he hy.1).trans (he' _ hy)⟩

theorem const (B : ArcChart F w d) (x : V) : B.Fixed (fun _ => x) x :=
  ⟨contDiffOn_const,fun _ => x,fun _ => x,fun _ _ => contDiffAt_const,Fast.const x,rfl,
    fun _ _ => rfl⟩

theorem pair (h : B.Fixed A x) (k : B.Fixed C y) :
    B.Fixed (fun p => (A p,C p)) (x,y) := by
  obtain ⟨u,a,hu,hl,ha,he⟩ := h.witness
  obtain ⟨v,b,hv,hm,hb,hf⟩ := k.witness
  exact ⟨h.smooth.prodMk k.smooth,fun p => (u p,v p),fun t => (a t,b t),
    fun p hp => (hu p hp).prodMk (hv p hp),Fast.pair hl hm,Prod.ext ha hb,
    fun z hz => Prod.ext (he _ hz) (hf _ hz)⟩

theorem post (h : B.Fixed A x) {f : V → E} (hf : ContDiff ℝ ∞ f) :
    B.Fixed (fun p => f (A p)) (f x) := by
  obtain ⟨u,a,hu,hl,ha,he⟩ := h.witness
  exact ⟨hf.comp_contDiffOn h.smooth,f ∘ u,f ∘ a,fun p hp => hf.contDiffAt.comp _ (hu p hp),
    Fast.apply hl hf,congrArg f ha,fun z hz => congrArg f (he z hz)⟩

theorem add {C : Ambient → V} {y : V} (h : B.Fixed A x) (k : B.Fixed C y) :
    B.Fixed (fun p => A p + C p) (x+y) :=
  (h.pair k).post (contDiff_fst.add contDiff_snd)

theorem sub {C : Ambient → V} {y : V} (h : B.Fixed A x) (k : B.Fixed C y) :
    B.Fixed (fun p => A p - C p) (x-y) :=
  (h.pair k).post (contDiff_fst.sub contDiff_snd)

theorem smul {r : Ambient → ℝ} {a : ℝ} (h : B.Fixed r a) (k : B.Fixed A x) :
    B.Fixed (fun p => r p • A p) (a • x) :=
  (h.pair k).post (contDiff_fst.smul contDiff_snd)

theorem apply {L : Ambient → V →L[ℝ] E} {M : V →L[ℝ] E} (h : B.Fixed L M)
    (k : B.Fixed A x) : B.Fixed (fun p => L p (A p)) (M x) :=
  (h.pair k).post (contDiff_fst.clm_apply contDiff_snd)

theorem differential (h : B.Fixed A x) :
    B.Fixed (fun p => fderivWithin ℝ A (F.S w) p) 0 := by
  obtain ⟨u,a,hu,hl,_,he⟩ := h.witness
  refine ⟨h.smooth.fderivWithin (F.unique w) (by simp),Dx u,fun _ => 0,hu.Dx,
    hl.dx hu,rfl,fun y hy => ?_⟩
  have hm := (F.open_inside w).mem_nhds hy
  have hs : F.S w ∈ 𝓝 y := mem_of_superset hm fun _ hz => hz.1
  have hd : A =ᶠ[𝓝 y] fun x => u (x,0) := (F.open_inside w).eventually_mem hy |>.mono he
  rw [fderivWithin_of_mem_nhds hs,hd.fderiv_eq]
  have hx : ∃ p ∈ B.U, B.path p = (y,0) := by
    exact B.cover hy
  obtain ⟨p,hp,hp'⟩ := hx
  have hu' := hu p hp
  rw [hp'] at hu'
  exact (((hu'.differentiableAt (by simp)).hasFDerivAt.comp y
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) y (0:ℝ))).fderiv)

end Fixed
end ArcChart
end Curvature.Initial.AngularDecay
