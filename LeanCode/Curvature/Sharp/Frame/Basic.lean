import Curvature.Heat.Setting.Metric
import Curvature.Sharp.Setting.Basic

/-!
# A single framed metric plane

For `st:sharp-b:setting` and `sc:sharp:frame-comparison`, separate
the spatial derivative bound for the density from the other
fixed-time assumptions. The derivative of the frame is taken using
the Levi-Civita connection and measured on its orthonormal inputs.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis)
open Heat.Plane (Comparable)

abbrev Word (r : ℕ) := Fin r → Fin 2
abbrev ListSpace (r : ℕ) := EuclideanSpace ℝ (Word r)
abbrev Basis₂ := Basis (Fin 2) ℝ X

theorem word_count (r : ℕ) : Fintype.card (Word r) = 2^r := by
  simp [Word]

variable {K : ℝ}

def frameGradient (P : Comparable K) (e : X → Basis₂) (x v : X) (i : Fin 2) : X :=
  fderiv ℝ (fun y => e y i) x v + Chart.christoffel P.g x v (e x i)

def frameLength (P : Comparable K) (e : X → Basis₂) (x : X) :=
  √(∑ a, ∑ i, P.g x (frameGradient P e x (e x a) i) (frameGradient P e x (e x a) i))

def densityBound (P : Comparable K) : Prop :=
  eLpNorm (fun x => WithLp.toLp 2 (fun i => fderiv ℝ P.ρ x (axis i)) : X → X) 2 volume ≤
    ENNReal.ofReal K

/-- The default is the sharp trace hypothesis. The heat calculus can also
use a smooth orthonormal frame without any global derivative bound by
taking the extended bound to be infinity. -/
structure Leaf (K : ℝ) (M : ℝ≥0∞ := ENNReal.ofReal K) where
  P : Comparable K
  e : X → Basis₂
  smooth : ∀ i, ContDiff ℝ ∞ (fun x => e x i)
  ortho : ∀ x i j, P.g x (e x i) (e x j) = if i = j then 1 else 0
  bound : eLpNorm (frameLength P e) 4 volume ≤ M

namespace Leaf

variable {M : ℝ≥0∞} (L : Leaf K M)

def density : Prop := densityBound L.P

abbrev Pivot (r : ℕ) := Lp (ListSpace r) 2 L.P.μ

abbrev length (x : X) := frameLength L.P L.e x

theorem length_nonneg (x : X) : 0 ≤ L.length x := Real.sqrt_nonneg _

theorem gradient_smooth (i : Fin 2) :
    ContDiff ℝ ∞ (fun z : X × X => frameGradient L.P L.e z.1 z.2 i) :=
  (((L.smooth i).fderiv_right (by simp)).comp contDiff_fst).clm_apply contDiff_snd |>.add
    ((((contDiffOn_univ.mp L.P.chart.smooth_christoffel).comp contDiff_fst).clm_apply
      contDiff_snd).clm_apply ((L.smooth i).comp contDiff_fst))

theorem length_continuous : Continuous L.length := by
  have hh (a i : Fin 2) : Continuous (fun x => frameGradient L.P L.e x (L.e x a) i) :=
    (L.gradient_smooth i).continuous.comp (continuous_id.prodMk (L.smooth a).continuous)
  exact (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun i _ =>
    (L.P.smooth.continuous.clm_apply (hh a i)).clm_apply (hh a i)).sqrt

theorem mem_four (L : Leaf K) : MemLp L.length 4 volume :=
  ⟨L.length_continuous.aestronglyMeasurable,L.bound.trans_lt ENNReal.ofReal_lt_top⟩

end Leaf
end Curvature.Sharp.Frame
