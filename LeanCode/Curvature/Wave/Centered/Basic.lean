import Curvature.Wave.CompactEvolution

/-!
# Smooth coefficients on a centred time slab

For Lemma 27.20 (`st:einstein-b:local-linear`), spatial compactness of
the perturbation of a constant system will supply all mixed bounds on
both translated time intervals.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Wave

variable {d q : ℕ} {S : System d q} {T lam Λ : ℝ}

def centeredSlab (T : ℝ) : Set (Point d) := Icc (-T) T ×ˢ univ

def FixedOutside {E : Type*} (T r : ℝ) (f : Point d → E) : Prop :=
  ∃ c : E, ∀ p ∈ centeredSlab T, r ≤ ‖p.2‖ → f p = c

structure Centered (S : System d q) (T lam Λ r : ℝ) : Prop where
  time : 0 < T
  positive : 0 < lam
  order : lam ≤ Λ
  A₀_smooth : ContDiffOn ℝ ∞ S.A₀ (centeredSlab T)
  A_smooth : ∀ j, ContDiffOn ℝ ∞ (S.A j) (centeredSlab T)
  B_smooth : ContDiffOn ℝ ∞ S.B (centeredSlab T)
  A₀_const : FixedOutside T r S.A₀
  A_const : ∀ j, FixedOutside T r (S.A j)
  B_const : FixedOutside T r S.B
  A₀_sym : ∀ p ∈ centeredSlab T, IsSelfAdjoint (S.A₀ p)
  A_sym : ∀ j p, p ∈ centeredSlab T → IsSelfAdjoint (S.A j p)
  coercive : ∀ p ∈ centeredSlab T, S.CoerciveAt lam Λ p

end Curvature.Wave
