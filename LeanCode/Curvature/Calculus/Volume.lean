import Curvature.Measure.Coarea.Background.Volume

/-!
# Cartesian boxes and Euclidean volume

Part 2, `st:xb-009:volume`. The coordinate formula includes coincident
faces. The two measures agree on these sets and on every bounded and
every open set in the other assertions.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Volume

variable {ι : Type*} [Fintype ι]

def box (a b : ι → ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, a i ≤ x i ∧ x i ≤ b i}

theorem box_volume {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i) :
    let V := ∏ i, (b i - a i)
    let μ := (volume : Measure (EuclideanSpace ℝ ι))
    μ (box a b) = ENNReal.ofReal V ∧ μ.completion (box a b) = ENNReal.ofReal V ∧
    μ (box a b) < ∞ ∧ μ.completion (box a b) < ∞ ∧
    (μ (box a b)).toReal = V ∧ (μ.completion (box a b)).toReal = V := by
  intro V μ
  have hn (i) (_ : i ∈ Finset.univ) : 0 ≤ b i - a i := sub_nonneg.mpr (hab i)
  have he : μ (box a b) = ENNReal.ofReal V :=
    (Coarea.box_volume a b).trans (ENNReal.ofReal_prod_of_nonneg hn).symm
  have ht := he.trans_lt ENNReal.ofReal_lt_top
  have hr := congrArg ENNReal.toReal he |>.trans
    (ENNReal.toReal_ofReal (Finset.prod_nonneg hn))
  exact ⟨he, he, ht, ht, hr, hr⟩

theorem bounded {S : Set (EuclideanSpace ℝ ι)} (h : Bornology.IsBounded S) :
    volume S < ∞ ∧ (volume : Measure (EuclideanSpace ℝ ι)).completion S < ∞ :=
  ⟨Coarea.bounded_volume h, Coarea.bounded_volume h⟩

theorem open_pos {S : Set (EuclideanSpace ℝ ι)} (h : IsOpen S) (hne : S.Nonempty) :
    0 < volume S ∧ 0 < (volume : Measure (EuclideanSpace ℝ ι)).completion S := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨a,b,_,_,hs,hv⟩ := Coarea.open_contains_box h hx
  have H := hv.trans_le (measure_mono hs)
  exact ⟨H,H⟩

end Curvature.Volume
