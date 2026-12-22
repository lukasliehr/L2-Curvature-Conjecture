import Curvature.Optical.Bootstrap.Resolvent.Bulk.Maps
import Curvature.Optical.Bootstrap.Face
import Curvature.Optical.Massive.Correction.Bilinear.Lapse

/-!
# The known forcing of the real summand resolvent

For `st:fd112-2:resolvent` the zeroth order term is the imaginary
multiple of the included, lapse-weighted input. Put that scalar
inside the constant real-linear map. Its norm is unchanged.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X Cutoff slab)
open Heat (Profiles)
open Massive (Xq)
open Massive.EnergyProduct (restrict)
open Massive.Besov (Bulk)
open Massive.Correction.Bilinear (lapse_product)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 550000

variable {χ : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace χ p K₀ h η s)
    {O V W : Type*} [NormedAddCommGroup O] [NormedAddCommGroup V] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W]

section Cost

variable [NormedSpace ℝ O] [NormedSpace ℝ V]

def forcingCost (K₀ : ℝ) (j : O →L[ℝ] W) (ι : V →L[ℝ] W) :=
  max ‖j‖ (‖ι‖ * (Massive.Multiplier.cost * (3 * massiveCost K₀)))

theorem forcingCost_nonneg (K₀ : ℝ) (j : O →L[ℝ] W) (ι : V →L[ℝ] W) :
    0 ≤ forcingCost K₀ j ι :=
  le_max_of_le_left (norm_nonneg j)

end Cost

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def lapsed (f : Slab s V) : Slab s V :=
  (lapse_product A.massive A.small χ (Lp.memLp f)).1.toLp _

theorem lapsed_ae (f : Slab s V) :
    ⇑(lapsed A f) =ᵐ[slab s] fun z => A.setting.n z • f z :=
  (lapse_product A.massive A.small χ (Lp.memLp f)).1.coeFn_toLp

theorem lapsed_Xq (f : Slab s V) :
    Xq χ .two (joint s V (lapsed A f)) ≤
      ENNReal.ofReal (Massive.Multiplier.cost * (3 * massiveCost K₀)) *
        Xq χ .two (restrict s f) := by
  obtain ⟨hm,_,hb⟩ := lapse_product A.massive A.small χ (Lp.memLp f)
  rw [ENNReal.ofReal_mul Massive.Multiplier.cost_pos.le]
  exact (joint_toLp_Xq χ hm).trans_le hb

section Field

variable [NormedSpace ℝ O] (j : O →L[ℝ] W) (ι : V →L[ℝ] W)

def forcing (a : Slab s O) (f : Slab s V) : Bulk s W :=
  j.compLpL 2 _ (joint s O a) + (Complex.I • ι).compLpL 2 _ (joint s V (lapsed A f))

theorem forcing_slab (a : Slab s O) (f : Slab s V) :
    (joint s W).symm (forcing A j ι a f) =
      j.compLpL 2 _ a + (Complex.I • ι).compLpL 2 _ (lapsed A f) := by
  apply (joint s W).injective
  rw [LinearIsometryEquiv.apply_symm_apply,map_add,joint_compLpL,joint_compLpL]
  rfl

theorem forcing_ae (a : Slab s O) (f : Slab s V) :
    ⇑((joint s W).symm (forcing A j ι a f)) =ᵐ[slab s]
      fun z => j (a z) + Complex.I • ι (A.setting.n z • f z) := by
  rw [forcing_slab]
  exact (Lp.coeFn_add _ _).trans ((j.coeFn_compLpL a).add
    (((Complex.I • ι).coeFn_compLpL (lapsed A f)).trans
      ((lapsed_ae A f).fun_comp (Complex.I • ι))))

end Field

variable [InnerProductSpace ℝ O] [FiniteDimensional ℝ O] [FiniteDimensional ℂ W]

theorem forcing_Xq (j : O →L[ℝ] W) (ι : V →L[ℝ] W) (a : Slab s O) (f : Slab s V) :
    Xq χ .two (forcing A j ι a f) ≤ ENNReal.ofReal (forcingCost K₀ j ι) *
      (Xq χ .two (restrict s a) + Xq χ .two (restrict s f)) := by
  have ha := bulk_Xq_map χ j (joint s O a)
  have hf := bulk_Xq_map χ (Complex.I • ι) (joint s V (lapsed A f))
  rw [joint_Xq,← ofReal_norm] at ha
  rw [← ofReal_norm,norm_smul,Complex.norm_I,one_mul] at hf
  rw [forcing,mul_add]
  refine (bulk_Xq_add χ _ _).trans (add_le_add (ha.trans ?_) (hf.trans ?_))
  · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
  refine (mul_le_mul_right (lapsed_Xq A f) _).trans ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (norm_nonneg ι)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _

end Curvature.Optical.Bootstrap.Resolvent
