import Curvature.Parabolic.Continuation.Norms
import Curvature.Analysis.CurveIntegral
import Curvature.Parabolic.Pointwise.Constructor

/-!
# Compatibility of all path derivatives

The inclusions between Sobolev orders are bounded linear maps,
so each time derivative belongs to the same common realization.
The closed interval is not enlarged in this argument.
-/

open Set
open scoped ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation

open Graph (Plane Label strip)
open Sobolev (Hs)

namespace Path

def restrict {J K : Set ℝ} (p : Path J) (h : K ⊆ J) : Path K where
  order := p.order
  common j t ht := p.common j t (h ht)
  smooth j a b hab hK := p.smooth j a b hab (hK.trans h)

theorem restrict_remainder {J K : Set ℝ} (p : Path J) (h : K ⊆ J) :
    (p.restrict h).remainder = p.remainder := rfl

theorem slice_smooth {J : Set ℝ} (p : Path J) {t : ℝ} (ht : t ∈ J) :
    ContDiff ℝ ∞ (fun x => p.remainder (t,x)) := by
  apply contDiff_infty.mpr
  intro n
  rw [p.remainder_eq (j := n+2) (by omega) ht]
  exact Hs.realRepresentative_contDiff (by push_cast; linarith) _

variable {a b : ℝ} (p : Path (Icc a b)) (hab : a < b)

def jet (l j : ℕ) := iteratedDerivWithin l (p.order j) (Icc a b)

def curve (l j : ℕ) : C(Icc a b,H j) :=
  ⟨fun t => p.jet l j t.val,(p.jet_continuous j hab Subset.rfl l).restrict⟩

theorem curve_deriv (l j : ℕ) (t : Icc a b) :
    HasDerivWithinAt (CurveIntegral.extend hab.le (p.curve hab l j))
      (p.curve hab (l+1) j t) (Icc a b) t :=
  (p.jet_derivative j hab Subset.rfl l t.property).congr
    (fun s hs => CurveIntegral.extend_coe hab.le _ ⟨s,hs⟩) (CurveIntegral.extend_coe hab.le _ t)

/-- Realise a single path as a constant family with zero parameter dimension. -/
def family : Pointwise.Family hab (univ : Set (Sobolev.Domain 0)) :=
  Pointwise.Family.ofPaths hab isOpen_univ (fun l j _ => p.curve hab l j)
    (fun _ _ => contDiffOn_const)
    (fun _ _ h _ _ t => by
      change realLower _ 2 ℝ (p.jet 0 _ t) = p.jet 0 _ t
      simp only [jet,iteratedDerivWithin_zero]
      exact p.lower h t.property)
    (fun l j _ _ t => p.curve_deriv hab l j t)

theorem family_value {w : Label} (hw : w ∈ strip (Icc a b)) :
    (p.family hab).value (0,w) = p.remainder w := by
  have he := (p.family hab).eval 0 (le_refl 2) (mem_univ (0 : Sobolev.Domain 0)) ⟨w.1,hw.1⟩ w.2
  change _ = Hs.realRepresentative (p.jet 0 2 w.1) w.2 at he
  rw [jet,iteratedDerivWithin_zero] at he
  exact he

end Path
end Curvature.Parabolic.Continuation
