import Curvature.Initial.IncomingMultipliers.Entries

/-!
# Uniform actions on every leaf of the trial prefix

Lemma 53.22 (`st:fd067-2:incoming`). Instantiate the common
bounds on the original rotated graph and the explicitly chosen
closed slice. No change of the horizontal measure is made.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.IncomingMultipliers
open Parabolic.Graph (Field Ambient Label Plane Φ slope)
open Continuity (times)
open RicciCoordinates (Mat grad form)
open Sobolev (axis classicalGradient)
open ForcedStrip.Norms (Horizontal Represents size)
open Horizontal.FourierDerivative (part)
open PlanarMultipliers (Action)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open Local (rotate)

def cost (A B : ℝ) : ℝ := (Entry.common A B).choose

theorem cost_one (A B : ℝ) : 1 ≤ cost A B := (Entry.common A B).choose_spec.1

variable {A B : ℝ}

theorem ordinary (m : Entry) (hm : m.small = false) (s : Slice A B) :
    Bound (fun y => m.value (s.z y)) (cost A B) (cost A B * (s.d^2 * s.ε)) := by
  have he := (Entry.common A B).choose_spec.2 m s
  rw [Entry.factor,hm,if_neg (by decide : false ≠ true),mul_one] at he
  exact he

theorem strong (m : Entry) (hm : m.small = true) (s : Slice A B) :
    Bound (fun y => m.value (s.z y)) (cost A B * (s.d^2 * s.ε)) (cost A B * (s.d^2 * s.ε)) := by
  have he := (Entry.common A B).choose_spec.2 m s
  rw [Entry.factor,if_pos hm] at he
  exact he

theorem Result.enlarge {b d ε K L : ℝ} {g : Field} {f dt : Label → ℝ}
    (h : Result b d ε g f dt K) (hε : 0 ≤ ε) (hk : K ≤ L) :
    Result b d ε g f dt L := by
  have hp := mul_le_mul_of_nonneg_right hk (show 0 ≤ d^2 * ε by positivity)
  exact ⟨fun s hs i j => (h.metric s hs i j).enlarge hk hp,
    fun s hs i j => (h.inverse s hs i j).enlarge hk hp,
    fun s hs i j => (h.X s hs i j).enlarge hk hp,
    fun s hs i j => (h.gamma s hs i j).enlarge hk hp,
    fun s hs i j => (h.gamma_inv s hs i j).enlarge hk hp,
    fun s hs => (h.rho s hs).enlarge hk hp,
    fun s hs => (h.rho_inv s hs).enlarge hk hp,
    fun s hs => (h.lapse s hs).enlarge hk hp,
    fun s hs => (h.lapse_inv s hs).enlarge hk hp,
    fun s hs i j => (h.A s hs i j).enlarge hp hp,
    fun s hs i => (h.B s hs i).enlarge hp hp⟩

variable {C ε b d : ℝ} {g k : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}
    (h : TrialPrefix C ε g k Q u b d) (hs : d^2 * ε ≤ 1)
    (hi : Incoming.Result b h.prefix.cap d ε (rotate Q g) (rotate Q k) u.solution.f u.solution.dt A)
    (hc : IncomingCoefficients.Result b d ε (rotate Q g) u.solution.f u.solution.dt B)

include h hs hi hc in
theorem from_inputs :
    Result b d ε (rotate Q g) u.solution.f u.solution.dt (cost A B) := by
  let sample (s : ℝ) (ht : s ∈ times b) : Slice A B :=
    ⟨rotate Q g,rotate Q k,u.solution.f,u.solution.dt,b,d,ε,h.size,h.positive.le,hs,
      Local.of_radius h.rotated.local_data.toData,h.measures,h.prefix,hi,hc,s,ht⟩
  exact ⟨fun s ht i j => ordinary (.metric i j) rfl (sample s ht),
    fun s ht i j => ordinary (.inverse i j) rfl (sample s ht),
    fun s ht i j => ordinary (.tangent i j) rfl (sample s ht),
    fun s ht i j => ordinary (.gamma i j) rfl (sample s ht),
    fun s ht i j => ordinary (.gammaInv i j) rfl (sample s ht),
    fun s ht => ordinary .rho rfl (sample s ht),
    fun s ht => ordinary .rhoInv rfl (sample s ht),
    fun s ht => ordinary .lapse rfl (sample s ht),
    fun s ht => ordinary .lapseInv rfl (sample s ht),
    fun s ht i j => strong (.gap i j) rfl (sample s ht),
    fun s ht i => strong (.drift i) rfl (sample s ht)⟩

end Curvature.Initial.IncomingMultipliers
