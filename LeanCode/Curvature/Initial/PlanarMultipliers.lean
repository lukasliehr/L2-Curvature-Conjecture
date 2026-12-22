import Curvature.Initial.PlanarMultipliers.Second
import Curvature.Initial.PlanarMultipliers.Distribution

/-!
# Uniform planar multiplier ranges

Lemma 49.30, `st:fd062-2:multipliers`. The two endpoint bounds
depend only on the fixed planar embeddings. The same constant
works for both coefficient classes and every order in the stated
intervals. The operators on overlapping orders commute with Sobolev
inclusion, and agree on the compact core even for a C¹ coefficient.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.PlanarMultipliers
open Parabolic.Graph (Plane)
open Sobolev (Hs L2Class axis classicalGradient Gradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Measurable (testMap dense)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


def constant := max firstConstant secondConstant

theorem constant_one : 1 ≤ constant := firstConstant_one.trans (le_max_left ..)

variable {m : Field} {b : ℝ}

theorem first (H : First m) (hb : |b| ≤ 1) :
    Nonempty (Action m b (constant * firstCost m)) :=
  (H.action hb).elim fun A =>
    A.enlarge (mul_le_mul_of_nonneg_right (le_max_left ..) (firstCost_nonneg m))

theorem second (H : Second m) (hb : |b| ≤ 3/2) :
    Nonempty (Action m b (constant * secondCost m)) :=
  (H.action hb).elim fun A =>
    A.enlarge (mul_le_mul_of_nonneg_right (le_max_right ..) (secondCost_nonneg m))

/-- The order-independent bound can even be chosen independently
of the planar cutoff. -/
theorem uniform (_ : Sharp.Cutoff) : ∃ K : ℝ, 1 ≤ K ∧
    (∀ m : Field, First m → ∀ b : ℝ, |b| ≤ 1 → Nonempty (Action m b (K * firstCost m))) ∧
    (∀ m : Field, Second m → ∀ b : ℝ, |b| ≤ 3/2 → Nonempty (Action m b (K * secondCost m))) :=
  ⟨constant,constant_one,fun _ H _ => first H,fun _ H _ => second H⟩

theorem bounded_iff (hm : Continuous m) :
    MemLp m ⊤ volume ↔ ∃ M : ℝ, ∀ y, ‖m y‖ ≤ M := by
  constructor
  · intro h
    refine ⟨lpNorm m ⊤ volume,fun y => ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff lpNorm_nonneg,ofReal_lpNorm h,
      ← Sobolev.continuous_sup_eq_eLpNorm hm,ofReal_norm]
    exact le_iSup (fun x => ‖m x‖ₑ) y
  rintro ⟨M,hM⟩
  refine ⟨hm.aestronglyMeasurable,?_⟩
  rw [← Sobolev.continuous_sup_eq_eLpNorm hm]
  exact (iSup_le fun y => (ofReal_norm (m y)).ge.trans
    (ENNReal.ofReal_le_ofReal (hM y))).trans_lt ENNReal.ofReal_lt_top

theorem Action.lower {b' K K' : ℝ} (A : Action m b K) (B : Action m b' K') (h : b' ≤ b)
    (u : Horizontal b) : Hs.lower h (A.op u) = B.op (Hs.lower h u) := by
  have he : (Hs.lower h).comp A.op = B.op.comp (Hs.lower h) := by
    refine DFunLike.coe_injective ((dense b).equalizer ((Hs.lower h).comp A.op).continuous
      (B.op.comp (Hs.lower h)).continuous ?_)
    funext φ
    change Hs.lower h (A.op (testMap b φ)) = B.op (Hs.lower h (testMap b φ))
    rw [show Hs.lower h (testMap b φ) = testMap b' φ from Hs.lower_ofSchwartz h _]
    exact ((A.test φ).lower h).unique (B.test φ)
  exact DFunLike.congr_fun he u

end Curvature.Initial.PlanarMultipliers
