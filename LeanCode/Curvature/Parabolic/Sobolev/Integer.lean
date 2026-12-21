import Curvature.Parabolic.Fourier.Partial

/-!
# Integer derivative sums with the exact coefficient maximum

Lemma `st:parabolic:sobolev` (b). Use the factorial identity on
the actual weak derivative classes. The zeroth coefficient is
included, also when the order is zero.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace Real ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Parabolic
open Sobolev (Domain L2Class Hs MultiIndex coordinateDirections directional weight Complexified)
variable {d : ℕ} {s t : ℝ} {E : Type*} [NormedAddCommGroup E]
open Sobolev (indices coefficient HasWeakPartial)

def integerCost (j d : ℕ) : ℝ := ((indices d j).sup (coefficient j) : ℕ)

theorem coefficient_le {j : ℕ} {α : MultiIndex d} (h : α ∈ indices d j) :
    (coefficient j α : ℝ) ≤ integerCost j d :=
  Nat.cast_le.mpr (Finset.le_sup (f := coefficient j) h)

theorem integerCost_one (j d : ℕ) : 1 ≤ integerCost j d := by
  refine le_trans ?_ (coefficient_le (j := j) (α := (0 : MultiIndex d)) (by simp))
  exact_mod_cast (show 1 ≤ coefficient j (0 : MultiIndex d) from Sobolev.coefficient_pos j _)

theorem integerCost_pos (j d : ℕ) : 0 < integerCost j d :=
  one_pos.trans_le (integerCost_one j d)

theorem integer_estimate (j : ℕ) (g : MultiIndex d → L2Class d E) :
    (∑ α ∈ indices d j, ‖g α‖^2) ≤ (∑ α ∈ indices d j, (coefficient j α : ℝ) * ‖g α‖^2) ∧
    (∑ α ∈ indices d j, (coefficient j α : ℝ) * ‖g α‖^2) ≤
      integerCost j d * (∑ α ∈ indices d j, ‖g α‖^2) := by
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun α _ => le_mul_of_one_le_left (sq_nonneg _)
      (by exact_mod_cast (show 1 ≤ coefficient j α from Sobolev.coefficient_pos j α)),
    Finset.sum_le_sum fun _ ha => mul_le_mul_of_nonneg_right (coefficient_le ha) (sq_nonneg _)⟩

section Complex
variable [InnerProductSpace ℂ E] [CompleteSpace E]

def integerPartial (j : ℕ) (f : Hs (j:ℝ) d E) (α : MultiIndex d) : L2Class d E :=
  if h : α ∈ indices d j then
    Hs.physical (sub_nonneg.mpr (Nat.cast_le.mpr (Sobolev.mem_indices.mp h))) (Hs.partialClass α f)
  else 0

theorem integerPartial_weak (j : ℕ) (f : Hs (j:ℝ) d E) (α : MultiIndex d)
    (h : α ∈ indices d j) :
    HasWeakPartial ⊤ α (Hs.physical (Nat.cast_nonneg _) f) (integerPartial j f α) := by
  rw [integerPartial,dif_pos h,Sobolev.weakPartial_fourier]
  refine ((Hs.fourier_physical _ (Hs.partialClass α f)).trans
    (Hs.frequency_partialClass α f)).trans ?_
  filter_upwards [Hs.fourier_physical (Nat.cast_nonneg _) f] with ξ hξ
  rw [hξ]
  rfl

def integerSize (j : ℕ) (f : Hs (j:ℝ) d E) :=
  √(∑ α ∈ indices d j, ‖integerPartial j f α‖^2)

theorem integer_bounds (j : ℕ) (f : Hs (j:ℝ) d E) :
    integerSize j f ^ 2 ≤ ‖f‖^2 ∧ ‖f‖^2 ≤ integerCost j d * integerSize j f ^ 2 := by
  rw [integerSize,Real.sq_sqrt (by positivity),Hs.integer_norm_sq (integerPartial_weak j f)]
  exact integer_estimate j _

end Complex

section Real
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def realIntegerPartial (j : ℕ) (f : Hs.realSpace (j:ℝ) d E) (α : MultiIndex d) : L2Class d E :=
  if h : α ∈ indices d j then
    Hs.realPhysical (by norm_num : (0:ℝ) ≤ 0) (realPartialOf 0 j α E
      (by rw [zero_add]; exact Nat.cast_le.mpr (Sobolev.mem_indices.mp h)) f)
  else 0

theorem realIntegerPartial_weak (j : ℕ) (f : Hs.realSpace (j:ℝ) d E) (α : MultiIndex d)
    (h : α ∈ indices d j) :
    HasWeakPartial ⊤ α (Hs.realPhysical (Nat.cast_nonneg _) f) (realIntegerPartial j f α) := by
  rw [realIntegerPartial,dif_pos h]
  exact realPartialOf_weak le_rfl _ _ _ _

def realIntegerSize (j : ℕ) (f : Hs.realSpace (j:ℝ) d E) :=
  √(∑ α ∈ indices d j, ‖realIntegerPartial j f α‖^2)

theorem real_integer_bounds (j : ℕ) (f : Hs.realSpace (j:ℝ) d E) :
    realIntegerSize j f ^ 2 ≤ ‖f‖^2 ∧ ‖f‖^2 ≤ integerCost j d * realIntegerSize j f ^ 2 := by
  rw [realIntegerSize,Real.sq_sqrt (by positivity),
    Hs.real_integer_norm_sq (realIntegerPartial_weak j f)]
  exact integer_estimate j _

end Real
end Curvature.Parabolic
