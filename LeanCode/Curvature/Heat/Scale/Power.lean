import Curvature.Heat.Calculus
import Curvature.Interpolation.Lower
import Curvature.Atoms.WeakRegular.Quarter

/-!
# Resolvent powers and their preimage spaces

Lemma 49.3 (`st:fm062-1:scale`). Use H with the map R^(a/2)
as the isometric model of its image with the preimage norm.
The exponent zero gives the identity, even over the point zero
of the compact interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology ComplexOrder InnerProductSpace
noncomputable section

namespace Curvature.Heat.Scale

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsPositiveContraction R)
    (hi : Function.Injective R)
    {a b s t : ℝ}

def symbol (a : ℝ) : C(Y,ℝ) :=
  ⟨fun y => (y : ℝ) ^ max a 0,(Real.continuous_rpow_const (le_max_right _ _)).comp
    continuous_subtype_val⟩

theorem symbol_apply (ha : 0 ≤ a) (y : Y) : symbol a y = (y : ℝ) ^ a := by
  simp only [symbol,ContinuousMap.coe_mk,max_eq_left ha]

theorem symbol_mul (ha : 0 ≤ a) (hb : 0 ≤ b) :
    symbol a * symbol b = symbol (a+b) := by
  ext y
  rw [ContinuousMap.mul_apply,symbol_apply ha,symbol_apply hb,symbol_apply (add_nonneg ha hb)]
  rcases y.property.1.eq_or_lt with he|he
  · rw [← he]
    rcases ha.eq_or_lt with rfl|ha'
    · simp
    rw [Real.zero_rpow ha'.ne',Real.zero_rpow (add_pos_of_pos_of_nonneg ha' hb).ne',zero_mul]
  · exact (Real.rpow_add he a b).symm

theorem symbol_one : symbol 1 = coord := by
  ext y
  rw [symbol_apply zero_le_one,Real.rpow_one,coord_apply]

theorem symbol_quarter : symbol (1/4) = ClosedForm.quarterSymbol := by
  ext y
  rw [ClosedForm.quarterSymbol_apply,symbol_apply (by norm_num)]

theorem symbol_le (a : ℝ) : ‖symbol a‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro y
  change ‖(y : ℝ) ^ max a 0‖ ≤ 1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg y.property.1 _)]
  exact Real.rpow_le_one y.property.1 y.property.2 (le_max_right _ _)

def power (a : ℝ) := hR.calculus (symbol a)

theorem power_mul (ha : 0 ≤ a) (hb : 0 ≤ b) : power hR a * power hR b = power hR (a+b) := by
  rw [power,power,power,← map_mul,symbol_mul ha hb]

theorem power_one : power hR 1 = R := by rw [power,symbol_one,hR.calculus_coord]

theorem power_norm (a : ℝ) : ‖power hR a‖ ≤ 1 :=
  (hR.norm_calculus_le (symbol a)).trans (symbol_le a)

theorem power_symm (a : ℝ) : IsSelfAdjoint (power hR a) :=
  hR.calculus_selfAdjoint _

theorem power_half : power hR (1/2) * power hR (1/2) = R := by
  rw [power_mul hR (by norm_num) (by norm_num),show (1:ℝ)/2+1/2 = 1 by norm_num,power_one]

include hi
theorem power_injective (ha : a ∈ Ioc (0:ℝ) 1) : Function.Injective (power hR a) := by
  have he : power hR (1-a) * power hR a = R := by
    rw [power_mul hR (sub_nonneg.mpr ha.2) ha.1.le,sub_add_cancel,power_one]
  intro x y h
  apply hi
  rw [← he]
  exact congrArg (power hR (1-a)) h

theorem dense (ha : a ∈ Ioc (0:ℝ) 1) : DenseRange (power hR a) := by
  have hk : (power hR a).ker = ⊥ := LinearMap.ker_eq_bot.mpr (power_injective hR hi ha)
  have he := (power hR a).orthogonal_ker
  rw [(power_symm hR a).adjoint_eq,hk,Submodule.bot_orthogonal_eq_top] at he
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr he.symm

def pair : Interpolation.Pair ℂ H H H :=
  Interpolation.inclusion (power hR (1/2)).toLinearMap
    (power_injective hR hi (by norm_num : (1:ℝ)/2 ∈ Ioc (0:ℝ) 1))

theorem mem_total (x : H) : x ∈ (pair hR hi).total :=
  Interpolation.Pair.mem_inclusion _ x

end Curvature.Heat.Scale
