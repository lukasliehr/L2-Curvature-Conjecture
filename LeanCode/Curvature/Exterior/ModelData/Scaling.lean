import Curvature.Einstein.FixedCylinder.Bounds
import Curvature.Exterior.ModelScales
import Curvature.Extension.Ball.Comparison
import Curvature.Extension.Classical.Final.Dyadic.Scaling

/-!
# Cartesian data on the model ball

Step 1 of `st:fd094-1:comparison`. The affine substitution scales
each derivative by exactly 1/16. Commuting the spatial derivatives
turns any ordered word into a single summand of the annular norm.
-/

open Filter Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.ModelData

open Einstein (SpatialVector)
open Einstein.ConstraintFields (Field)
open Einstein.FixedCylinder (spatialNorm)
open Extension.Classical (classicalPartial holderNorm)
open Sobolev (directional coordinateDirections axis)

def shellPoint (R : ℝ) (c y : SpatialVector) : SpatialVector :=
  R⁻¹ • c + (1/16 : ℝ) • y

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem derivative (u : SpatialVector → E) (R : ℝ) (c y : SpatialVector) :
    fderiv ℝ (u ∘ shellPoint R c) y = (1/16 : ℝ) • fderiv ℝ u (shellPoint R c y) := by
  change fderiv ℝ (fun x => u (R⁻¹ • c + (1/16 : ℝ) • x)) y = _
  rw [fderiv_comp_smul (f := fun z : SpatialVector => u (R⁻¹ • c + z)) (1/16 : ℝ),
    fderiv_comp_add_left]
  rfl

private theorem directions (u : SpatialVector → E) (R a : ℝ) (c : SpatialVector)
    (l : List SpatialVector) :
    directional l (a • (u ∘ shellPoint R c)) =
      (a * (1/16 : ℝ)^l.length) • (directional l u ∘ shellPoint R c) := by
  induction l with
  | nil => simp [directional]
  | cons v l ih =>
    funext y
    change fderiv ℝ (directional l (a • (u ∘ shellPoint R c))) y v = _
    rw [ih,fderiv_const_smul_field,Pi.smul_apply,smul_apply,derivative,smul_apply,
      smul_smul,mul_assoc,Pi.smul_apply,List.length_cons,pow_succ]
    rfl

theorem partial_scale (u : SpatialVector → E) (R a : ℝ) (c : SpatialVector) (β : Weighted.Index)
    (y : SpatialVector) :
    classicalPartial β (a • (u ∘ shellPoint R c)) y =
      (a * (1/16 : ℝ)^Weighted.degree β) • classicalPartial β u (shellPoint R c y) := by
  rw [classicalPartial,directions,Sobolev.coordinateDirections_length]
  rfl

variable {f u : Field} {R a : ℝ} {c : SpatialVector}

theorem spatial_holder (hR : 0 < R) (hc : c ∈ buffer R 0)
    (ha : a ∈ Icc (0:ℝ) 1) (hf : ContDiffOn ℝ ∞ f (ball 0 2))
    (he : EqOn f (a • (u ∘ shellPoint R c)) (ball 0 2)) (m : ℕ) (α : ℝ) :
    spatialNorm m f ≤ holderNorm shell m α u := by
  refine iSup_le fun i => iSup_le fun hi => iSup_le fun w => iSup₂_le fun y hy => ?_
  let β : Weighted.JetIndex m := ⟨Weighted.multiplicity w,
    Weighted.mem_indices.mpr ((Weighted.degree_multiplicity w).trans_le hi)⟩
  have hn := isOpen_ball.mem_nhds hy
  have hg := he.eventuallyEq_of_mem hn
  have hs := (hf.contDiffAt hn).congr_of_eventuallyEq hg.symm
  have hm : shellPoint R c y ∈ shell := ModelScales.shell_mem hR hc hy
  refine le_trans ?_ (Extension.Classical.Final.partial_le_holderNorm u hm m α β)
  rw [← ofReal_norm,(hg.iteratedFDeriv ℝ i).eq_of_nhds]
  change ENNReal.ofReal ‖iteratedFDeriv ℝ i _ y (axis ∘ w)‖ ≤ _
  rw [Extension.Ball.string_eq_coordinate w hs]
  change ENNReal.ofReal ‖classicalPartial β.val (a • (u ∘ shellPoint R c)) y‖ ≤ _
  rw [partial_scale,norm_smul,Real.norm_of_nonneg
    (mul_nonneg ha.1 (pow_nonneg (by norm_num) _))]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (by positivity) ha.2).trans (pow_le_one₀ (by norm_num) (by norm_num))))

end Curvature.Exterior.ModelData
