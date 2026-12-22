import Curvature.Initial.AngularDecay.Fields
import Curvature.Initial.ForcedStrip.Angular.Round

/-!
# Joint fields and the two angular derivatives

Take the angular derivatives in the joint interior before restricting
to a direction. The closed-strip variation is fixed by continuity.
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

variable {B : ArcChart F w d} {A : Sphere → Ambient → V} {a : ℝ → V}
    {C : Sphere → Ambient → E} {b : ℝ → E}


theorem Limit.congr {u v : Room → V} {a b : ℝ → V} (hu : B.Limit u a)
    (he : ∀ p ∈ B.U, v (B.path p) = u (B.path p)) (hb : ∀ t, a t = b t) :
    B.Limit v b :=
  Fast.congr hu (Tail.all fun _ hz => (B.open_set.eventually_mem (B.mem hz)).mono he)
    (.of_forall fun t => (hb t).symm)

namespace Joint

theorem fixed (h : B.Joint A a) (hs : S2 F) : B.Fixed (A w) (a 0) := by
  refine ⟨(h.regular.restrict w).smooth,_,_,smooth_lift hs B h.regular,h.limit,rfl,?_⟩
  intro x _
  simp [lift]

theorem const (B : ArcChart F w d) (x : V) :
    B.Joint (fun _ _ => x) (fun _ => x) := ⟨.constant x,Fast.const x⟩

theorem add {C : Sphere → Ambient → V} {b : ℝ → V} (h : B.Joint A a) (k : B.Joint C b) :
    B.Joint (fun z p => A z p + C z p) (fun t => a t + b t) :=
  ⟨h.regular.add k.regular,Fast.add h.limit k.limit⟩

theorem sub {C : Sphere → Ambient → V} {b : ℝ → V} (h : B.Joint A a) (k : B.Joint C b) :
    B.Joint (fun z p => A z p - C z p) (fun t => a t - b t) :=
  ⟨h.regular.sub k.regular,Fast.sub h.limit k.limit⟩

theorem smul {r : Sphere → Ambient → ℝ} {a : ℝ → ℝ} (h : B.Joint r a) (k : B.Joint C b) :
    B.Joint (fun z p => r z p • C z p) (fun t => a t • b t) :=
  ⟨h.regular.smul k.regular,Fast.smul h.limit k.limit⟩

theorem apply {L : Sphere → Ambient → V →L[ℝ] E} {M : ℝ → V →L[ℝ] E} (h : B.Joint L M)
    (k : B.Joint A a) : B.Joint (fun z p => L z p (A z p)) (fun t => M t (a t)) :=
  ⟨h.regular.apply k.regular,Fast.clm_apply h.limit k.limit⟩

theorem array {ι : Type*} [Fintype ι] {U : Sphere → Ambient → EuclideanSpace ℝ ι}
    {M : ℝ → EuclideanSpace ℝ ι} (h : ∀ i, B.Joint (fun z p => U z p i) (fun t => M t i)) :
    B.Joint U M := ⟨JointRegular.array fun i => (h i).regular,
      Fast.euclidean fun i => (h i).limit⟩

theorem differential (h : B.Joint A a) (hs : S2 F) :
    B.Joint (fun z p => fderivWithin ℝ (A z) (F.S z) p) (fun _ => 0) := by
  have hh := smooth_lift hs B h.regular
  refine ⟨h.regular.differential,(h.limit.dx hh).congr ?_ (fun _ => rfl)⟩
  intro p hp
  have hm := (F.open_inside (d.arc p.1)).mem_nhds (B.inside hp)
  have hn : F.S (d.arc p.1) ∈ 𝓝 (B.X p) := mem_of_superset hm fun _ hz => hz.1
  change fderivWithin ℝ (A (d.arc p.1)) (F.S (d.arc p.1)) (B.X p) = _
  rw [fderivWithin_of_mem_nhds hn]
  exact (((hh p hp).differentiableAt (by simp)).hasFDerivAt.comp (f := fun x => (x,p.1)) (B.X p)
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) (B.X p) p.1)).fderiv

private theorem turn_at {u : Room → V} {x : Ambient} {t : ℝ}
    (hu : DifferentiableAt ℝ u (x,t)) :
    deriv (fun s => u (x,s)) t = Dt u (x,t) :=
  (hu.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))).deriv

theorem first (h : B.Joint A a) (hs : S2 F) :
    B.Fixed (F.variation w d A 1) (deriv a 0) := by
  have hh := smooth_lift hs B h.regular
  refine ⟨(h.regular.variation hs d 1).smooth,_,_,hh.Dt,h.limit.dt hh,rfl,fun x hx => ?_⟩
  obtain ⟨p,hp,he⟩ := B.cover hx
  have hd := hh p hp
  rw [he] at hd
  rw [h.regular.variation_inside hs d 1 hx,iteratedDeriv_one]
  exact turn_at (hd.differentiableAt (by simp))

theorem second (h : B.Joint A a) (hs : S2 F) :
    B.Fixed (F.variation w d A 2) (deriv (deriv a) 0) := by
  have hh := smooth_lift hs B h.regular
  refine ⟨(h.regular.variation hs d 2).smooth,_,_,hh.Dt.Dt,
    (h.limit.dt hh).dt hh.Dt,rfl,fun x hx => ?_⟩
  obtain ⟨p,hp,he⟩ := B.cover hx
  have hd := hh p hp
  have hd' := hh.Dt p hp
  rw [he] at hd hd'
  rw [h.regular.variation_inside hs d 2 hx,iteratedDeriv_succ (n := 1),iteratedDeriv_one]
  have het : deriv (fun t => A (d.arc t) x) =ᶠ[𝓝 0] fun t => Dt (lift d A) (x,t) := by
    have hc : ContinuousAt (fun t : ℝ => (x,t)) 0 := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.eventually ((hd.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp))]
      with t ht using turn_at (ht.differentiableAt one_ne_zero)
  exact het.deriv_eq.trans (turn_at (hd'.differentiableAt (by simp)))

end Joint
end ArcChart
end Curvature.Initial.AngularDecay
