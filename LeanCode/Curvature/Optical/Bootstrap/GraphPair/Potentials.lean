import Curvature.Optical.Bootstrap.GraphPair.Derivative
import Curvature.Optical.Bootstrap.GraphPair.Variation
import Curvature.Optical.Bootstrap.GraphPair.Real
import Curvature.Optical.Bootstrap.GraphPair.Borel

/-!
# The scalar summand and its five norms

For `st:fd113-1:graph-pair` use the diagonal of the frozen input
calculation. The real error has the opposite sign to the correction
in the velocity. The fourth norm is bounded at every time.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphPair

open Sharp (X Cutoff)
open Massive (W₁ block₁)
open Massive.Graph (Models)
open Sobolev (L2Class Hs)
open Heat (Profiles)
open Heat.Parameter (Time)
open Planar.Bands (extend extend_mem)

variable {C : Cutoff} {p : Profiles} {K₀ h η s L : ℝ} (A : SmallFace C p K₀ h η s)
    (M : ∀ t, Models block₁ (A.family.slice t) L)

local notation "X₂" => L2Class 2 W₁
local notation "V" => Hs 1 2 W₁

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

local notation "Y" => Lp W₁ (4/3) (volume : Measure X)

local instance : Fact ((1:ℝ≥0∞) ≤ 4/3) :=
  ⟨by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num),one_mul]; norm_num⟩

open Massive.Slice (half)
open Hodge (intervalMeasure)

def diagonal (t : Time s) := forcing A M t (U₁ A M t)

def diagonalCost (K₀ L : ℝ) :=
  |GraphSource.errorCost K₀| + variationCost K₀ L (bulkCost K₀) (fourCost K₀)

theorem diagonal_continuous (hL : 1 ≤ L) : Continuous (diagonal A M) :=
  (source_continuous A).sub (variation_continuous A M hL (U₁_continuous A M))

theorem diagonal_bulk (hL : 1 ≤ L) :
    eLpNorm (diagonal A M) 2 (intervalMeasure s) ≤ ENNReal.ofReal (diagonalCost K₀ L * η^2) := by
  have hn := variationCost_nonneg K₀ hL (bulkCost K₀) (fourCost K₀)
  rw [diagonalCost,add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  have he := (source_bulk A).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (le_abs_self _) (sq_nonneg _)))
  exact (eLpNorm_sub_le (source_continuous A).aestronglyMeasurable
    (variation_continuous A M hL (U₁_continuous A M)).aestronglyMeasurable
    (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add he (U₁_variation A M hL))

def primitive (t : Time s) := realHs 1 (U₁ A M t)
def derivative (t : Time s) := realL2 (speed A M t (U₁ A M t))
def remainder (t : Time s) := -realHs (1/2) (velocityCorrection A M t (diagonal A M t))
def atHalf (t : Time s) := realHs (1/2) (Hs.lower half.2.le (U₁ A M t))

theorem primitive_continuous : Continuous (primitive A M) :=
  (realHs 1).continuous.comp (U₁_continuous A M)

theorem derivative_continuous (hL : 1 ≤ L) : Continuous (derivative A M) :=
  realL2.continuous.comp (velocity_continuous A M (diagonal_continuous A M hL))

theorem remainder_continuous (hL : 1 ≤ L) : Continuous (remainder A M) :=
  ((realHs (1/2)).continuous.comp
    (velocityCorrection_continuous A M (diagonal_continuous A M hL))).neg

theorem primitive_deriv (hL : 1 ≤ L) (t : Time s) :
    HasDerivWithinAt (extend fun a => Hs.realPhysical zero_le_one (primitive A M a))
      (derivative A M t) (Icc 0 s) t := by
  have hd := realL2.hasFDerivAt.comp_hasDerivWithinAt t.val (U₁_deriv A M hL t)
  refine hd.congr_of_mem ?_ t.property
  intro r hr
  let a : Time s := ⟨r,hr⟩
  exact (extend_mem _ a).trans ((realHs_physical zero_le_one (U₁ A M a)).trans
    (congrArg realL2 (extend_mem (fun b => Hs.physical zero_le_one (U₁ A M b)) a).symm))

theorem primitive_eq (t : Time s) :
    Hs.realPhysical half.1.le (atHalf A M t) =
      Hs.realPhysical zero_le_one (primitive A M t) :=
  realHs_lower_physical half.1.le half.2.le _

theorem scalar_eq (t : Time s) :
    ⇑(derivative A M t + Hs.realPhysical half.1.le (remainder A M t)) =ᵐ[volume]
      fun x => scalarDatum A (t,x) := by
  erw [← real_velocity A M t (diagonal A M t)]
  exact realL2_datum A t

def totalCost (K₀ L : ℝ) :=
  |bulkCost K₀| + |bulkCost K₀ + velocityCost K₀ (diagonalCost K₀ L)| +
    |halfCost K₀| + |fourCost K₀| + |velocityCost K₀ (diagonalCost K₀ L)|

def five {s : ℝ} (W : Time s → Hs.realSpace 1 2 X) (D : Time s → L2Class 2 X)
    (w₀ : Hs.realSpace (1/2) 2 X) (E : Time s → Hs.realSpace (1/2) 2 X) :=
  eLpNorm W 2 (intervalMeasure s) + eLpNorm D 2 (intervalMeasure s) + ‖w₀‖ₑ +
    (⨆ t, eLpNorm (Hs.realPhysical zero_le_one (W t)) 4 volume) +
    eLpNorm E 2 (intervalMeasure s)

theorem five_bound (hL : 1 ≤ L) (a : Time s) :
    five (primitive A M) (derivative A M) (atHalf A M a) (remainder A M) ≤
      ENNReal.ofReal (totalCost K₀ L * η) := by
  have hc := diagonal_continuous A M hL
  have hb := diagonal_bulk A M hL
  have h₁ := (eLpNorm_mono fun t => realHs_le 1 (U₁ A M t)).trans (U₁_bulk A M)
  have h₂ := (eLpNorm_mono fun t => realL2_le (velocity A M t (diagonal A M t))).trans
    (velocity_bulk A M hc hb)
  have h₃ : ‖atHalf A M a‖ₑ ≤ ENNReal.ofReal (halfCost K₀ * η) :=
    (enorm_le_iff_norm_le.mpr (realHs_le _ _)).trans (U₁_half A M a)
  have h₄ (t : Time s) : eLpNorm (Hs.realPhysical zero_le_one (primitive A M t)) 4 volume ≤
      ENNReal.ofReal (fourCost K₀ * η) := by
    rw [primitive,realHs_physical]
    exact (realL2_four _).trans (U₁_four A M t)
  have h₅ : eLpNorm (remainder A M) 2 (intervalMeasure s) ≤
      ENNReal.ofReal (velocityCost K₀ (diagonalCost K₀ L) * η) := by
    refine (eLpNorm_mono ?_).trans (velocityCorrection_bulk A M hc hb)
    intro t
    rw [remainder,norm_neg]
    exact realHs_le _ _
  have hη := A.positive
  have hn (a : ℝ) : ENNReal.ofReal (a*η) ≤ ENNReal.ofReal (|a| * η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hη.le)
  unfold totalCost
  have he := add_le_add (add_le_add (add_le_add (add_le_add (h₁.trans (hn _)) (h₂.trans (hn _)))
    (h₃.trans (hn _))) ((iSup_le h₄).trans (hn _))) (h₅.trans (hn _))
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at he
  simp only [← add_mul] at he
  exact he

end Curvature.Optical.Bootstrap.GraphPair
