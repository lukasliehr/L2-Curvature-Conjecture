import Curvature.Initial.Annulus.Cutoff
import Curvature.Initial.Physical

/-!
# The threshold, physical pair, and normalized auxiliary pair

Definition 43.5 (`st:fm054-1:cutoff-input`). Fix the whole tuple of
annulus constants before choosing the datum. The normalized physical
fields belong to the same selection as the auxiliary fields.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus

open Extension.Classical (X Sym eSym B Choices Setup Matrix3 matrixField metricTrace project)
open Extension.Classical.Boundary (Fields)

variable {c : Choices} {S : Setup c}

structure Parameters (S : Setup c) where
  W : Witness S S.δ_star
  cut : Cutoff
  η₀ : ℝ
  range : η₀ ∈ Ioo (0:ℝ) S.δ_star

namespace Parameters

variable (p : Parameters S)

def η₁ := min p.η₀ (min 1 (2 * p.cut.size 0 * p.W.Cm 0)⁻¹)

theorem pos : 0 < 2 * p.cut.size 0 * p.W.Cm 0 :=
  mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le p.cut.one_le)) (p.W.annular_pos _)

theorem eta_range : 0 < p.η₁ ∧ p.η₁ ≤ p.η₀ ∧ p.η₁ ≤ 1 :=
  ⟨lt_min p.range.1 (lt_min zero_lt_one (inv_pos.mpr p.pos)),min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _)⟩

end Parameters

structure CutoffInput (p : Parameters S) where
  d : Input
  small : d.η ≤ ENNReal.ofReal p.η₁

namespace CutoffInput

variable {p : Parameters S} (D : CutoffInput p)

theorem small₀ : D.d.η ≤ ENNReal.ofReal p.η₀ :=
  D.small.trans (ENNReal.ofReal_le_ofReal p.eta_range.2.1)

theorem strict : D.d.η < ENNReal.ofReal S.δ_star :=
  D.small₀.trans_lt ((ENNReal.ofReal_lt_ofReal_iff S.δ_star_range.1).mpr p.range.2)

def w : Fields c D.d.data S.s :=
  selected S D.d (D.strict.le.trans (ENNReal.ofReal_le_ofReal p.W.threshold.2))

theorem bounds : Guarantees S D.d D.w p.W.C p.W.Cm p.W.T := p.W.bounds _ D.strict

abbrev g₀ := matrixField D.w.g
abbrev k₀ := matrixField D.w.k

def h (y : X) := D.g₀ ((4:ℝ) • y)
def l (y : X) := (4:ℝ) • D.k₀ ((4:ℝ) • y)
def ξ (p : Parameters S) (y : X) := p.cut.χ ((4:ℝ) • y)

def g (y : X) : Matrix3 := 1 + ξ p y • (D.h y - 1)
def k (y : X) : Matrix3 := project (D.g y) (ξ p y • D.l y)

theorem physical :
    Physical.Result D.d p.W.C p.W.T
      (Atoms.NormalizedWeights.scaleH D.w.g) (Atoms.NormalizedWeights.scaleK 1 D.w.k) :=
  Physical.result D.bounds p.W.ge_one p.W.tame_pos

theorem h_eq : D.h = matrixField (Atoms.NormalizedWeights.scaleH D.w.g) := rfl

theorem l_eq : D.l = matrixField (Atoms.NormalizedWeights.scaleK 1 D.w.k) :=
  (Physical.second_eq D.w.k).symm

theorem normalized (y : X) :
    D.g y = p.cut.metric D.g₀ ((4:ℝ) • y) ∧
    D.k y = (4:ℝ) • p.cut.second D.g₀ D.k₀ ((4:ℝ) • y) := by
  refine ⟨rfl,?_⟩
  rw [k,l,smul_comm (ξ p y),Extension.Classical.Final.scaled_project]
  rfl

theorem trace_physical (y : X) : metricTrace D.h D.l y = 0 := by
  rw [D.h_eq,D.l_eq]
  exact (D.physical.constrained y).1

theorem small_real : D.d.η.toReal ≤ p.η₁ := by
  simpa only [ENNReal.toReal_ofReal p.eta_range.1.le] using!
    ENNReal.toReal_mono ENNReal.ofReal_ne_top D.small

theorem small_product : p.cut.size 0 * (p.W.Cm 0 * D.d.η.toReal) ≤ 1/2 := by
  have he : D.d.η.toReal ≤ (2 * p.cut.size 0 * p.W.Cm 0)⁻¹ :=
    D.small_real.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [← one_div,le_div_iff₀ p.pos] at he
  linarith

end CutoffInput
end Curvature.Initial.Annulus
