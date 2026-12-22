import Curvature.Initial.AngularDecay.Result
import Curvature.Initial.AngularDecay.Parameters
import Curvature.Initial.AngularFiniteness

/-!
# Rapid graph decay and finiteness of angular remainders

Lemma `st:fd062-2:decay`. Every real decay exponent is allowed.
The horizontal frame in the graph norms need not be the frame
of the smooth parameter chart. All estimates include both caps.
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

open MeasurableScale (Word Letter jet)
open Local (rotate)

theorem Rapid.uniform {A : Ambient → V} (h : Rapid F w A) (m : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : Word, l.length ≤ m → ∀ z ∈ box 2,
      ‖jet 2 (A ∘ F.X w) l z‖ ≤ C * power (-L) z.2 := by
  let I := Σ n : Fin (m+1), Fin n.val → Letter
  choose D hd hb using fun i : I => h.bound (List.ofFn i.2) L hL
  refine ⟨∑ i, D i,Finset.sum_nonneg fun i _ => hd i,fun l hl z hz => ?_⟩
  let i : I := ⟨⟨l.length,Nat.lt_succ_of_le hl⟩,l.get⟩
  have he : List.ofFn i.2 = l := List.ofFn_get l
  have hh := hb i z hz
  rw [he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hd j) (Finset.mem_univ _)) (power_pos _ _).le)

theorem Rapid.family {ι : Type*} [Fintype ι] {A : ι → Ambient → V}
    (h : ∀ i, Rapid F w (A i)) (m : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : Word, l.length ≤ m → ∀ z ∈ box 2,
      ∑ i, ‖jet 2 (A i ∘ F.X w) l z‖ ≤ C * power (-L) z.2 := by
  choose D hd hb using fun i => (h i).uniform m hL
  refine ⟨∑ i, D i,Finset.sum_nonneg fun i _ => hd i,fun l hl z hz => ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hb i l hl z hz

theorem all {C ε : ℝ} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}
    (hs : S2 F) (H : NormalizedPrefix C ε g k (F.Q w) u 2)
    (hf : EqOn (F.f w) u.solution.f (box 2)) (B : ArcChart F w d) :
    Result F g w d ∧ AngularFiniteness.AtDirection g F w d :=
  ⟨of_prefix hs H B,AngularFiniteness.of_prefix hs H hf (of_prefix hs H B)⟩

end Curvature.Initial.AngularDecay
