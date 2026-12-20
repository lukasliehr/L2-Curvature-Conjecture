import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Trajectories on time intervals

Definition 29.11, `st:fd031-1:solution` (part06.tex, lines 3404–3413).
Total representatives carry no conditions outside the time interval.
-/

open Set

namespace Curvature.Optical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a singleton interval the only constraint on the value is graph membership. -/
structure Solution (U : Set (ℝ × E)) (V : ℝ × E → E) (I : Set ℝ) (z : ℝ → E) : Prop where
  nonempty : I.Nonempty
  interval : I.OrdConnected
  cont : ContinuousOn z I
  graph : ∀ t ∈ I, (t, z t) ∈ U
  deriv : I.Nontrivial → ∀ t ∈ I, HasDerivWithinAt z (V (t, z t)) I t

namespace Solution

variable {U : Set (ℝ × E)} {V : ℝ × E → E} {I J : Set ℝ} {z : ℝ → E}

theorem hasDerivWithinAt (h : Solution U V I z) (t : ℝ) (ht : t ∈ I) :
    HasDerivWithinAt z (V (t, z t)) I t := by
  rcases I.subsingleton_or_nontrivial with hI | hI
  · have hs : I = {t} := hI.eq_singleton_of_mem ht
    rw [hs]
    simp [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  · exact h.deriv hI t ht

theorem restrict (h : Solution U V I z) (hJI : J ⊆ I) (hne : J.Nonempty)
    (hc : J.OrdConnected) : Solution U V J z where
  nonempty := hne
  interval := hc
  cont := h.cont.mono hJI
  graph t ht := h.graph t (hJI ht)
  deriv _ t ht := (h.hasDerivWithinAt t (hJI ht)).mono hJI

end Solution
end Curvature.Optical
