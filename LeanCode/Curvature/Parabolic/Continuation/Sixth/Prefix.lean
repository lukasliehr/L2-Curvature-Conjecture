import Curvature.Parabolic.Continuation.Sixth.Estimate
import Curvature.Parabolic.Continuation.Sixth.Equation

/-!
# Energy growth on closed prefixes

Combine the equation and the string bounds in `sc:paracont:continuation`.
The argument also applies if the upper endpoint is infinite.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Continuation.Sixth
open Sobolev (directional axis)
open Graph (Field)
open Threshold (Lstar ε)
open ForcingFive (F constant)

variable {a b D M t : ℝ} {S : WithTop ℝ} {g k : Field}
    (u : Solution g k a S)
    (hs : ∀ t ∈ domain a S, ContDiff ℝ ∞ (F g k t (slice u t)))
    (hw : ∀ t ∈ domain a S, ∀ l : List (Fin 2), l.length ≤ 5 →
      (eLpNorm (directional (l.map axis) (F g k t (slice u t))) 2 volume).toReal ≤
        Lstar * ε * ‖u.path.order 7 t‖ + constant D M * (1 + ‖mid (u.path.order 7 t)‖))

include hs hw

theorem differential_of_strings (hab : a < b) (hb : Icc a b ⊆ domain a S) (ht : t ∈ Icc a b)
    {v : H 6} (hv : HasDerivWithinAt (u.path.order 6) v (Icc a b) t) :
    2 * ⟪u.path.order 6 t,v⟫ + ‖u.path.order 7 t‖^2 ≤
      B D M * (1 + ‖u.path.order 6 t‖^2) := by
  have he := absorb (hs t (hb ht)) (forcing_represents u hab hb ht hv) (hw t (hb ht))
  have hh := energy_bound he
  have hmid : mid (u.path.order 7 t) = u.path.order 6 t := u.path.lower (by decide) (hb ht)
  rwa [hmid] at hh

/-- This sharper estimate holds for every attained time, also for
a solution on a half-line. The initial singleton is allowed. -/
theorem growth_of_strings (hb : b ∈ domain a S) :
    1 + ‖u.path.order 6 b‖^2 ≤
      Real.exp (B D M * (b-a)) * (1 + ‖u.initial 6‖^2) := by
  rcases hb.1.eq_or_lt with he|hab
  · subst b
    simp [Solution.initial]
  have hi : Icc a b ⊆ domain a S :=
    fun _ ht => ⟨ht.1,(WithTop.coe_le_coe.mpr ht.2).trans_lt hb.2⟩
  refine growth hab.le (u.path.smooth 6 a b hab hi).continuousOn ?_
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  have hv := u.path.jet_derivative 6 hab hi 0 ht'
  rw [iteratedDerivWithin_zero] at hv
  refine ⟨_,hv.hasDerivAt (Icc_mem_nhds ht.1 ht.2),?_⟩
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (differential_of_strings u hs hw hab hi ht' hv)

end Curvature.Parabolic.Continuation.Sixth
