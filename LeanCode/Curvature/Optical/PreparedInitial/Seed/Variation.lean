import Curvature.Initial.Strip.Charts
import Curvature.Initial.ForcedStrip.Angular.Round
import Curvature.Initial.InverseJets

/-!
# Variation of the inverse at a fixed Cartesian point

For `st:fm096-2:cap-seed`, the point of evaluation is constant but
its coordinates in the rotating basis vary. The height arguments
are ordered as (parameter, time, horizontal position), as in the
joint strip theorem. The second derivative uses all three slots.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.PreparedInitial.Seed.Moving

open Curvature.Initial
open Parabolic.Graph (Ambient Plane Label)
open Continuity.Parameters (Family)
open ForcedStrip (Jet)
open Strip.Charts (Site y z inverse strict)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

local notation "Point" => Parabolic.Pointwise.Point Plane

variable (F : Family) {p : Site}

def height (r : Point) := Strip.Charts.height F r.1 r.2
def argument (p : Site) : Point := (p.2,inverse F p,y F p)

theorem root (hp : p ∈ strict F) : height F (argument F p) = z F p := by
  have h := (Strip.Charts.joint F).root p (Strip.Charts.strict_subset F hp)
  exact (Parabolic.Graph.vertical_Φ _ _).symm.trans (congrArg Parabolic.Graph.vertical h.2)

theorem interior (hp : p ∈ strict F) : inverse F p ∈ Ioo (-2:ℝ) 2 := by
  have ht := (Strip.Charts.root_inverse F (Strip.Charts.strict_subset F hp)).1
  have hh : Strip.Charts.height F p.2 (inverse F p,y F p) = z F p := root F hp
  constructor
  · refine ht.1.lt_of_ne fun he => hp.2.1.ne ?_
    rw [← he,Strip.Charts.flat F hp.1 _ (by constructor <;> norm_num)] at hh
    exact hh
  · refine ht.2.lt_of_ne fun he => hp.2.2.ne ?_
    rw [he] at hh
    exact hh.symm

theorem smooth_height (hp : p ∈ strict F) : ContDiffAt ℝ ∞ (height F) (argument F p) := by
  have ho : IsOpen (Parabolic.Pointwise.core (-2) 2 F.Λ) :=
    F.isOpen.prod (isOpen_Ioo.prod isOpen_univ)
  exact (Strip.Charts.joint F).smooth_height.contDiffAt
    (mem_of_superset (ho.mem_nhds (show argument F p ∈ _ from ⟨hp.1,interior F hp,trivial⟩))
      fun _ h => ⟨h.1,Ioo_subset_Icc_self h.2.1,trivial⟩)

theorem speed_pos (hp : p ∈ strict F) :
    0 < fderiv ℝ (height F) (argument F p) (0,1,0) := by
  have ht := interior F hp
  have he : (fun t => Strip.Charts.residual F (p,t)) =ᶠ[𝓝 (inverse F p)]
      fun t => height F (p.2,t,y F p) - z F p := by
    filter_upwards [lt_mem_nhds ht.1] with t h
    exact congrArg (· - z F p) (GraphExtension.plus_at (f := Strip.Charts.height F p.2) h.le _)
  have hd := (Strip.Charts.speed_pos F hp.1 (Ioo_subset_Icc_self ht))
  rw [← Strip.Charts.root_speed F hp.1 (Ioo_subset_Icc_self ht),he.deriv_eq,deriv_sub_const] at hd
  exact hd.trans_eq (InverseJets.timeSlope_eq (smooth_height F hp)).symm

private theorem pair {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → E} {g : ℝ → G}
    {a b c : E} {u v w : G} (hf : Jet f a b c) (hg : Jet g u v w) :
    Jet (fun t => (f t,g t)) (a,u) (b,v) (c,w) := by
  simpa only [ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,
    add_zero,zero_add] using
    (hf.linear (ContinuousLinearMap.inl ℝ E G)).add (hg.linear (ContinuousLinearMap.inr ℝ E G))

private theorem row (T : Point →L[ℝ] ℝ) (u : Plane) (b : ℝ) (v : Plane) :
    T (u,b,v) = T (0,1,0) * b + T (0,0,v) + T (u,0,0) := by
  have h : (u,b,v) = b • ((0,1,0) : Point) + (0,0,v) + (u,0,0) := by
    simp
  rw [h,map_add,map_add,map_smul,smul_eq_mul,mul_comm b]

variable (x : Ambient) (l : ℝ → Plane)

def time (t : ℝ) := inverse F (x,l t)
def horizontal (t : ℝ) := y F (x,l t)
def vertical (t : ℝ) := z F (x,l t)

local notation "r" => argument F (x,l 0)
local notation "df" => fderiv ℝ (height F) r
local notation "d₂f" => fderiv ℝ (fderiv ℝ (height F)) r
local notation "dy" => iteratedDeriv 1 (horizontal F x l) 0
local notation "dl" => iteratedDeriv 1 l 0

structure Rule (v a : ℝ) : Prop where
  positive : 0 < df (0,1,0)
  first : df (0,1,0) * v = iteratedDeriv 1 (vertical F x l) 0 - df (0,0,dy) - df (dl,0,0)
  second : df (0,1,0) * a = iteratedDeriv 2 (vertical F x l) 0 -
    df (0,0,iteratedDeriv 2 (horizontal F x l) 0) - df (iteratedDeriv 2 l 0,0,0) -
    d₂f (dl,v,dy) (dl,v,dy)

theorem variation (hp : (x,l 0) ∈ strict F) (hl : ContDiffAt ℝ ∞ l 0) :
    Rule F x l (iteratedDeriv 1 (time F x l) 0) (iteratedDeriv 2 (time F x l) 0) := by
  have hc : ContDiffAt ℝ ∞ (fun t => (x,l t)) 0 := contDiffAt_const.prodMk hl
  have hm := (isOpen_univ.prod F.isOpen).mem_nhds
    (show (x,l 0) ∈ (univ : Set Ambient) ×ˢ F.Λ from ⟨trivial,hp.1⟩)
  have hy : ContDiffAt ℝ ∞ (horizontal F x l) 0 :=
    ((Strip.Charts.smooth_y F).contDiffAt hm).comp 0 hc
  have hz : ContDiffAt ℝ ∞ (vertical F x l) 0 :=
    ((Strip.Charts.smooth_z F).contDiffAt hm).comp 0 hc
  have hs : ContDiffAt ℝ ∞ (time F x l) 0 :=
    (Strip.Charts.joint_inverse_at F (Strip.Charts.strict_subset F hp)).comp 0 hc
  have hj := pair (Jet.of_smooth hl) (pair (Jet.of_smooth hs) (Jet.of_smooth hy))
  have he := (hj.chain (smooth_height F hp)).eq (Jet.of_smooth hz)
    ((hc.continuousAt.eventually ((Strip.Charts.open_strict F).mem_nhds hp)).mono
      fun _ h => root F h)
  rw [show (l 0,time F x l 0,horizontal F x l 0) = r from rfl,
    row df dl,row df (iteratedDeriv 2 l 0)] at he
  refine ⟨speed_pos F hp,?_,?_⟩
  · rw [← he.1]
    ring
  · rw [← he.2]
    ring

end Curvature.Optical.PreparedInitial.Seed.Moving
