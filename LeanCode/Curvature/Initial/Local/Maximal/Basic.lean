import Curvature.Initial.Local.Data
import Curvature.Parabolic.Continuation.Sobolev
import Curvature.Parabolic.Continuation.Windows.Equation

/-!
# Admissible intervals for the initial graph

For Corollary 44.5 (`st:initial-local:maximal`), keep the finite
endpoints as a set of real numbers. A maximal graph has upper
endpoint in the reals with infinity adjoined. Its specification
does not depend on a choice of preparation constants.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.Local
open Parabolic
open Parabolic.Graph (Field Label Plane slope rhs strip)
open Parabolic.Continuation (domain ε₀)

def endpoints (g k : Field) (a : ℝ) (r₀ : Plane → ℝ) : Set ℝ :=
  {b | ∃ u : Continuation.Solution g k a ↑b, (∀ y, u.f (a,y) = a + r₀ y) ∧
    (∀ t ∈ domain a ↑b, ∀ y, ‖slope u.f (t,y)‖ < ε₀) ∧
    (∀ t ∈ domain a ↑b, ∀ y, 0 < u.dt (t,y))}

structure Maximal (g k : Field) (a : ℝ) (r₀ : Plane → ℝ) (S : WithTop ℝ) where
  solution : Continuation.Solution g k a S
  initial : ∀ y, solution.f (a,y) = a + r₀ y
  slope : ∀ t ∈ domain a S, ∀ y, ‖Graph.slope solution.f (t,y)‖ < ε₀
  speed : ∀ t ∈ domain a S, ∀ y, 0 < solution.dt (t,y)
  greatest : ∀ b ∈ endpoints g k a r₀, (b : WithTop ℝ) ≤ S

namespace Maximal
open Sobolev (axis Hs)

variable {a b t : ℝ} {S T : WithTop ℝ} {g k : Field} {I J : Set ℝ}

/-- The pointwise equation with derivatives taken on the path's own interval. -/
def Solves (g k : Field) {I : Set ℝ} (p : Continuation.Path I) :=
  ∀ t ∈ I, ∀ y, HasDerivWithinAt (fun s => p.height (s,y)) (rhs g k p.height (t,y)) I t

theorem solves (u : Continuation.Solution g k a S) : Solves g k u.path :=
  fun _ ht => u.time_derivative ht

theorem slice_slope {f h : Label → ℝ} (he : ∀ y, f (t,y) = h (t,y)) (y : Plane) :
    Graph.slope f (t,y) = Graph.slope h (t,y) :=
  PiLp.ext fun i => congrArg (fun F => lineDeriv ℝ F y (axis i)) (funext he)

theorem slice_order (p : Continuation.Path I) (q : Continuation.Path J) (hp : t ∈ I)
    (hq : t ∈ J) (he : ∀ y, p.height (t,y) = q.height (t,y)) (j : ℕ) :
    p.order j t = q.order j t := by
  apply Hs.realPhysical_injective (Nat.cast_nonneg j)
  apply Lp.ext
  have heq : (fun y => p.remainder (t,y)) = (fun y => q.remainder (t,y)) :=
    funext fun y => add_left_cancel (he y)
  exact (p.remainder_ae j hp).symm.trans ((EventuallyEq.of_eq heq).trans (q.remainder_ae j hq))

theorem later {t : ℝ} (h : (t : WithTop ℝ) < S) :
    ∃ b : ℝ, t < b ∧ (b : WithTop ℝ) < S := by
  obtain ⟨B,h₁,h₂⟩ := exists_between h
  obtain ⟨b,rfl⟩ := WithTop.ne_top_iff_exists.mp h₂.ne_top
  exact ⟨b,WithTop.coe_lt_coe.mp h₁,h₂⟩

theorem domain_interval (a : ℝ) (S : WithTop ℝ) : (domain a S).OrdConnected := by
  cases S using WithTop.recTopCoe with
  | top => rw [Continuation.domain_top]; exact ordConnected_Ici
  | coe b => rw [Continuation.domain_coe]; exact ordConnected_Ico

theorem domain_interior (h : (a : WithTop ℝ) < S) : (interior (domain a S)).Nonempty := by
  obtain ⟨b,hb,hS⟩ := later h
  exact (Set.nonempty_Ioo.mpr hb).mono (interior_maximal (fun t ht =>
    ⟨ht.1.le,(WithTop.coe_lt_coe.mpr ht.2).trans hS⟩) isOpen_Ioo)

theorem domain_prefix (ht : t ∈ domain a S) : Icc a t ⊆ domain a S :=
  fun _ hs => ⟨hs.1,(WithTop.coe_le_coe.mpr hs.2).trans_lt ht.2⟩

theorem path_smooth (p : Continuation.Path (domain a S)) (j : ℕ) :
    ContDiffOn ℝ ∞ (p.order j) (domain a S) := by
  intro t ht
  obtain ⟨b,hb,hS⟩ := later ht.2
  have ha := ht.1.trans_lt hb
  refine (p.smooth j a b ha (domain_prefix ⟨ha.le,hS⟩) t ⟨ht.1,hb.le⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)]
    with s hs hs' using ⟨hs.1,hs'.le⟩

theorem joint (p : Continuation.Path (domain a S)) :
    ContDiffOn ℝ ∞ p.height (strip (domain a S)) := by
  refine contDiffOn_fst.add ?_
  intro z hz
  obtain ⟨b,hb,hS⟩ := later hz.1.2
  have ha := hz.1.1.trans_lt hb
  have h := (p.restrict (domain_prefix (show b ∈ domain a S from ⟨ha.le,hS⟩))).joint ha
  refine (h z ⟨⟨hz.1.1,hb.le⟩,hz.2⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (continuous_fst.continuousAt (gt_mem_nhds hb))]
    with w hw hw' using ⟨⟨hw.1.1,hw'.le⟩,hw.2⟩

end Maximal
end Curvature.Initial.Local
