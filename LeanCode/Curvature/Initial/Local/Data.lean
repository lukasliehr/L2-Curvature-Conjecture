import Curvature.Parabolic.Continuation.Parameters

/-!
# Prepared graph data and solutions on arbitrary intervals

Definition 44.3 (`st:initial-local:data`). The thresholds are exactly
those of the coefficient lemma and the continuation argument. The
time interval may be closed at its upper end, without imposing any
extension on such a solution. Its Sobolev paths use the common real
order-zero realization of `Continuation.Path`.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Local
open Parabolic
open Parabolic.Graph (Field Plane Ambient Label strip)
open Parabolic.Continuation (ε₀ ε₀_pos ε₀_le)
open Parabolic.Coefficients (δ₀ δ₀_pos)
open RicciCoordinates (form)

structure Prepared (R : ℝ) (g k : Field) : Prop extends Graph.Data R g k where
  small : Graph.deviation g ≤ ε₀

variable {R : ℝ} {g k : Field} {a b : ℝ} {J : Set ℝ}

namespace Prepared
variable (h : Prepared R g k)
include h

theorem leading {p : Plane} (hp : ‖p‖ ≤ 2*ε₀) (y : Plane) (z : ℝ) :
    ‖(Graph.gamma (g (Graph.point y z)) p)⁻¹ - 1‖ ≤ 3*δ₀/4 := by
  simpa only [Graph.leading,zero_add] using h.toData.leading_small δ₀_pos h.small hp 0 0 y z

theorem bounds (x v : Ambient) :
    (1-ε₀) * ‖v‖^2 ≤ form (g x) v v ∧ form (g x) v v ≤ (1+ε₀) * ‖v‖^2 := by
  have he := (h.toData.deviation_le x).trans h.small
  refine ⟨Graph.ambient_lower he v,?_⟩
  have hu := (Graph.form_bound (g x-1) v v).trans
    (mul_le_mul_of_nonneg_right he (mul_self_nonneg ‖v‖))
  rw [Graph.form_sub,Graph.form_one,real_inner_self_eq_norm_sq,← sq] at hu
  linarith only [(abs_le.mp hu).2]

theorem continuation : Continuation.Data R (1-ε₀) (1+ε₀) g k :=
  ⟨h.toData,by linarith [ε₀_le],by linarith [ε₀_pos],h.bounds⟩

theorem exterior_closed (x : Ambient) (hx : R ≤ ‖x‖) : g x = 1 ∧ k x = 0 := by
  have ha (y : Ambient) (hy : y ∈ (closedBall 0 R)ᶜ) : g y = 1 ∧ k y = 0 :=
    h.exterior y (lt_of_not_ge (fun h => hy (mem_closedBall_zero_iff.mpr h)))
  have hc : x ∈ closure (closedBall (0:Ambient) R)ᶜ := by
    rw [closure_compl,interior_closedBall _ h.pos.ne']
    simpa [mem_ball] using hx
  have hg : EqOn g (fun _ => 1) (closedBall 0 R)ᶜ := fun y hy => (ha y hy).1
  have hk : EqOn k (fun _ => 0) (closedBall 0 R)ᶜ := fun y hy => (ha y hy).2
  exact ⟨hg.closure h.metric.continuous continuous_const hc,
    hk.closure h.tensor.continuous continuous_const hc⟩

end Prepared

structure Solution (g k : Field) (a : ℝ) (J : Set ℝ) where
  first : IsLeast J a
  path : Continuation.Path J
  dt : Label → ℝ
  regular : Continuation.Regular J path.height dt
  equation : Graph.equation g k J path.height dt

namespace Solution

variable (u : Solution g k a J)

abbrev r := u.path.remainder
abbrev f := u.path.height

def initial (j : ℕ) := u.path.order j a

theorem equation_at {t : ℝ} (ht : t ∈ J) (y : Plane) :
    HasDerivWithinAt (fun z => u.f (z,y)) (Graph.rhs g k u.f (t,y)) J t :=
  u.equation (show (t,y) ∈ strip J from ⟨ht,mem_univ _⟩) ▸ u.regular.time.derivative t ht y

include u in
theorem nontrivial : J.Nontrivial :=
  u.regular.time.interval.convex.nontrivial_iff_nonempty_interior.mpr u.regular.interior

def timeNorm (l j : ℕ) (s t : ℝ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range (l+1), ⨆ z ∈ Icc s t, ‖iteratedDerivWithin i (u.path.order j) (Icc s t) z‖ₑ

theorem timeNorm_finite (l j : ℕ) {s t : ℝ} (hst : s < t) (hJ : Icc s t ⊆ J) :
    u.timeNorm l j s t < ⊤ := by
  apply ENNReal.sum_lt_top.mpr
  intro i _
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (u.path.jet_continuous j hst hJ i)
  refine lt_of_le_of_lt (b := ENNReal.ofReal B) (iSup₂_le fun z hz => ?_) ENNReal.ofReal_lt_top
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hB z hz)

def ofHalfOpen {S : WithTop ℝ} (v : Continuation.Solution g k a S) :
    Solution g k a (Continuation.domain a S) :=
  ⟨⟨v.start,fun _ ht => ht.1⟩,v.path,v.dt,v.regular,v.equation⟩

def toHalfOpen {S : WithTop ℝ} (v : Solution g k a (Continuation.domain a S)) :
    Continuation.Solution g k a S :=
  ⟨v.first.1.2,v.path,v.dt,v.regular,v.equation⟩

end Solution
end Curvature.Initial.Local
