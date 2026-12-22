import Curvature.Initial.AngularDecay.Linear
import Curvature.Initial.ForcedStrip.Cap.Geometry
import Curvature.Initial.GraphExtension.Decay.Inputs

/-!
# The arc in a smooth rotation chart

A smooth chart rotation and the phase's fixed Cartesian frames
are separate choices. Their horizontal transition at angle zero
will be retained in the transport of all graph derivatives.
-/

open Filter Metric Set Matrix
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

open Parabolic.Graph (point pointMap)

def graph (Q : ℝ → Mat 3) (f : Space → ℝ) (p : Space) :=
  euclideanOperator (Q p.1) (point p.2.2 (f p))

structure ArcChart (F : Phase) (w : Sphere) (d : Direction w) where
  J : Set ℝ
  op : IsOpen J
  zero : 0 ∈ J
  Q : ℝ → Mat 3
  f : Space → ℝ
  rotation : ContDiffOn ℝ ∞ Q J
  orthogonal : ∀ t ∈ J, (Q t)ᵀ * Q t = 1
  last : ∀ t ∈ J, euclideanOperator (Q t) (axis 2) = (d.arc t).val
  smooth : ContDiffOn ℝ ∞ f (J ×ˢ interior)
  inverse : ∀ p ∈ J ×ˢ interior, graph Q f p ∈ F.S (d.arc p.1) ∧
    F.u (graph Q f p,d.arc p.1) = p.2.1
  jets : ∀ n m : ℕ, ∀ v : Fin n → Space, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ interior,
    ‖iteratedFDeriv ℝ n (fun p => f p - p.2.1) (atZero z) v‖ ≤ C * power (-(m:ℝ)) z.2

private theorem append_one (l : List Space) (v : Space) (u : Space → V) :
    Sobolev.directional (l ++ [v]) u = Sobolev.directional l (diff v u) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append,Sobolev.directional,ih]

theorem Fast.of_words {u : Space → V}
    (h : ∀ l, Base (Sobolev.directional l u) (fun _ => 0)) : Fast u (fun _ => 0) := by
  intro n
  induction n generalizing u with
  | zero => exact h []
  | succ n ih =>
    refine ⟨h [],fun v => ?_⟩
    rw [show refDiff v (fun _ => (0:V)) = fun _ => 0 by funext t; simp [refDiff]]
    refine ih fun l => ?_
    rw [← append_one]
    exact h _

namespace ArcChart

variable (B : ArcChart F w d)
def X := graph B.Q B.f
def P (p : Space) := B.f p - p.2.1
def U := B.J ×ˢ interior
theorem open_set : IsOpen B.U := B.op.prod interior_open
theorem mem {z : Label} (hz : z ∈ interior) : atZero z ∈ B.U := ⟨B.zero,hz⟩

theorem fast : Fast B.P (fun _ => 0) := by
  have hs : ContDiffOn ℝ ∞ B.P B.U := B.smooth.sub contDiffOn_snd.fst
  apply Fast.of_words
  intro l
  have hc : ContDiffOn ℝ ((1:ℕ):ℕ∞ω) (Sobolev.directional l B.P) B.U :=
    Sobolev.directional_contDiffOn B.open_set
      (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl (1+l.length))) le_rfl
  refine ⟨Tail.all fun z hz => ?_,contDiffAt_const,fun m => ?_⟩
  · simpa only [Nat.cast_one] using hc.contDiffAt (B.open_set.mem_nhds (B.mem hz))
  obtain ⟨C,hC,hb⟩ := B.jets l.length m l.get
  refine ⟨C,hC,Tail.all fun z hz => ?_⟩
  have he := Sobolev.directional_eq_iteratedFDeriv B.open_set
    (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl l.length))
    le_rfl l.get (B.mem hz)
  rw [List.ofFn_get] at he
  change ‖Sobolev.directional l B.P (atZero z) - 0‖ ≤ _
  rw [sub_zero,he]
  exact hb _ hz

theorem inside {p : Space} (hp : p ∈ B.U) : B.X p ∈ F.inside (d.arc p.1) := by
  have hh := B.inverse p hp
  exact ⟨hh.1,by rw [X,hh.2]; exact hp.2.1⟩

theorem height {p : Space} (hp : p ∈ B.U) : ⟪B.X p,(d.arc p.1).val⟫ = B.f p :=
  Local.height_axis (B.orthogonal _ hp.1) (B.last _ hp.1) _ _

theorem large {p : Space} (hp : p ∈ B.U) (hn : 1 < ‖p.2.2‖) : 1 < ‖B.X p‖ := by
  rw [X,graph,Local.norm_map (B.orthogonal _ hp.1)]
  exact hn.trans_le (le_of_sq_le_sq (by rw [Parabolic.Graph.point_norm_sq]
                                        exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _))

end ArcChart
end Curvature.Initial.AngularDecay
