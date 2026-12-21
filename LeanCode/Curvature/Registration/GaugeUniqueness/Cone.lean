import Curvature.Registration.GaugeUniqueness.Compare
import Curvature.Registration.GaugeUniqueness.Transport

/-!
# The common past harmonic cone

Use the original speed hypothesis only on the common cap. A slightly
larger speed works on an open neighbourhood for the principal metric.
The unprojected reduced equations hold strictly on the past side,
which suffices for the one-sided cone comparison.

See `st:registration:gauge-uniqueness`.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Registration.Gauge

open Einstein
open Sobolev (axis Domain)


variable {O : Set X} {g h : Field} {A : Prop} {b r C c : ℝ} {e d : Map} {x : X}

def Speed (g : Field) (b r C : ℝ) :=
  ∀ x ∈ cap b r, ∀ v : X, metric g x v v ≤ 0 → ‖spacePart v‖ ≤ C * |v 0|

namespace Harmonic

variable (p : Harmonic O b r g A e) (q : Harmonic O b r h A d)
    (hg : Datum O b r g) (hh : Datum O b r h)
    (hv : EqOn g h (cap b r)) (hj : EqOn (jet g) (jet h) (cap b r))

include p

theorem speed (hs : Speed g b r C) : Speed (changed g e) 0 r C := by
  intro x hx v hle
  have he : metric (changed g e) x = metric g (point b (spacePart x)) :=
    congrArg (fun z : Sym 4 => RicciCoordinates.form z.val) (p.pull_cap hx)
  rw [he] at hle
  exact hs _ (cap_point.mpr (by simpa only [mem_closedBall,dist_zero_right] using hx.2)) v hle

include hg

theorem reduced_zone (hr : 0 < r) :
    ∃ W, IsOpen W ∧ cap 0 r ⊆ W ∧ W ⊆ zone g e ∧
      (∀ x ∈ W, x 0 < 0 → e.symm x 0 < b) ∧
      ∀ x ∈ W, x 0 < 0 → reducedAt (changed g e) x := by
  obtain ⟨W,ho,hs,ht⟩ := p.past hr
  exact ⟨W ∩ zone g e,ho.inter (p.zone_open hg),subset_inter hs (p.zone_cap hg),
    inter_subset_right,fun x hx => ht x hx.1,
    fun x hx hh => p.reduced hg hx.2 (ht x hx.1 hh)⟩

omit p hg in
private theorem past_cone (hr : 0 < r) (hc : 0 < c) {W : Set X}
    (ho : IsOpen W) (hs : cap 0 r ⊆ W) :
    ∃ K : Cone.Data, K.radius = r ∧ K.speed = c ∧ K.center = 0 ∧ K.sign = -1 ∧
      0 < K.height ∧ K.closed ⊆ W := by
  obtain ⟨T,R,hT,hR,hb⟩ := cylinder_buffer hr ho hs
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hT (div_pos hr hc))
  have hl := lt_min_iff.mp ha'
  let K : Cone.Data := ⟨0,c,r,a,-1,hc,hr,ha.le,hl.2,Or.inl rfl⟩
  refine ⟨K,rfl,rfl,rfl,rfl,ha,?_⟩
  intro y hy
  have ht : -y 0 ∈ Icc 0 a := by simpa only [K,neg_one_mul] using hy.1
  have hx : dist (spacePart y) 0 ≤ r-c*|y 0| := hy.2
  have hm := hb (y 0) (by constructor <;> linarith [ht.1,ht.2,hl.1])
    (spacePart y) (mem_closedBall.mpr (hx.trans ((sub_le_self _ (by positivity)).trans hR.le)))
  rwa [point_spacePart] at hm

include q hh hv hj

theorem common_cone (hr : 0 < r) (hC : 0 < C) (hCc : C < c) (hs : Speed g b r C) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : X, -x 0 ∈ Icc 0 a → ‖spacePart x‖ ≤ r-c*|x 0| →
      x ∈ e.target ∧ x ∈ d.target ∧ changed g e x = changed h d x ∧
        (x 0 < 0 → d.symm x 0 < b) := by
  obtain ⟨U,hu,h₀,he,_,h₁⟩ := p.reduced_zone hg hr
  obtain ⟨V,hv',h₀',hd,h₂,h₃⟩ := q.reduced_zone hh hr
  obtain ⟨B,hB,hcap,hvB⟩ := speed_buffer hr hC hCc e.open_target p.target
    (p.changed_smooth hg) (p.speed hs)
  let W := (U ∩ V) ∩ B
  have ho : IsOpen W := (hu.inter hv').inter hB
  have hi : W ⊆ zone g e := fun _ hx => he hx.1.1
  have hi' : W ⊆ zone h d := fun _ hx => hd hx.1.2
  obtain ⟨K,hKr,hKc,hKy,hKσ,ha,hk⟩ :=
    past_cone hr (hC.trans hCc) ho (subset_inter (subset_inter h₀ h₀') hcap)
  have ht {x : X} (hx : 0 < K.sign * x 0) : x 0 < 0 := by
    rwa [hKσ,neg_one_mul,neg_pos] at hx
  have hca : K.CausalBound (changed g e) := by
    intro x hx u hc
    rw [hKc]
    exact hvB x (hk hx).2 u hc
  have hpt (y : Domain 3) (hy : y ∈ ball K.center K.radius) : point 0 y ∈ cap 0 r := by
    rw [hKy,hKr] at hy
    exact cap_point.mpr (ball_subset_closedBall hy)
  have hEq : EqOn (changed g e) (changed h d) K.closed :=
    K.metric_unique_open ho hk
      ((p.changed_smooth hg).mono (hi.trans inter_subset_left))
      (fun _ hx => admissible_regular (hi hx).2)
      (fun y hy hy' => h₁ y hy.1.1 (ht hy'))
      ((q.changed_smooth hh).mono (hi'.trans inter_subset_left))
      (fun _ hx => admissible_regular (hi' hx).2)
      (fun y hy hy' => h₃ y hy.1.2 (ht hy'))
      (fun _ hx => (hi (hk hx)).2) (K.speed_of_causal hca)
      (fun y hy => p.same_value q hv (hpt y hy))
      (fun y hy => congrFun (p.same_jet q hg hh hv hj (hpt y hy)) 0)
  refine ⟨K.height,ha,fun x hx hy => ?_⟩
  have hw : x ∈ K.closed := by
    rw [Cone.Data.closed,mem_setOf_eq,hKσ,hKy,hKc,hKr,neg_one_mul,dist_zero_right]
    exact ⟨hx,hy⟩
  exact ⟨(hi (hk hw)).1,(hi' (hk hw)).1,hEq hw,h₂ x (hk hw).1.2⟩

end Harmonic
end Curvature.Registration.Gauge
