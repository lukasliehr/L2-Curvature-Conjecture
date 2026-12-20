import Curvature.Extension.Radial.RightInverse.Representation
import Curvature.Extension.Classical.Sign.Basic

/-!
# Compatibility with reversal of the momentum source

The two uncoupled kernel sums commute with sign reversal in the
second slot, including at a translated centre.
-/

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction

noncomputable section

namespace Curvature.Extension.Radial

open Classical
open scoped RightInverse

theorem multiply_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (b : X →ᵇ ℝ) (u : Z E) : multiply b (-u) = -multiply b u :=
  map_neg (multiplyCLM E b) u

private theorem same_sign (z w : Correction) (h₁ : z.val.fst = w.val.fst)
    (h₂ : z.val.snd = -w.val.snd) : z = signCorrection w := by
  apply Subtype.ext
  exact (WithLp.equiv 2 (A Sym × Classical.T Sym)).injective (Prod.ext h₁ h₂)

private theorem sum_neg {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Dir → Z E →L[ℝ] F) (b : Dir → X →ᵇ ℝ) (u : Z E) :
    (∑ a, L a (multiply (b a) (-u))) = -(∑ a, L a (multiply (b a) u)) := by
  simp only [multiply_neg, map_neg, Finset.sum_neg_distrib]

theorem weightedSum_sign (b : Dir → X →ᵇ ℝ) (u : Y) :
    weightedSum b (signY u) = signCorrection (weightedSum b u) := by
  refine same_sign _ _ ((weightedSum_fst b (signY u)).trans (weightedSum_fst b u).symm) ?_
  have h := sum_neg (F := Classical.T Sym) scalarBound.vectorMatrix b u.snd
  exact (weightedSum_snd b (signY u)).trans
    (h.trans (congrArg Neg.neg (weightedSum_snd b u)).symm)

theorem Q_sign (χ : Transition) (h : X) (u : Y) :
    Q χ h (signY u) = signCorrection (Q χ h u) := by
  rw [Q_apply, Q_apply, weightedSum_sign]

end Curvature.Extension.Radial
