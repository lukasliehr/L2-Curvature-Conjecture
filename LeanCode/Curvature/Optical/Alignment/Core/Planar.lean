import Curvature.Optical.Alignment.Gradients.Blocks
import Curvature.Optical.Alignment.Multipliers
import Curvature.Optical.Alignment.Residual
import Curvature.Sharp.MixedL4

/-!
# The spatial endpoint for a cut function on a planar family

The analytic part of Lemma `st:fd115-3:core`, for a function on a family of leaves in planar labels.
The coordinate fields `Z_a = ∂_a` have bounded length and covariant derivatives in `L²(dy)`, so that
the products `ϑ₁z_ab` with their frame components are multipliers of the block norm. The derivatives
of `ϑ₀F` are the sum of `(∂_aϑ₀)ϑ₁F` and `(ϑ₁z_ab)(ϑ₀∂_{e_b}F)`, and their blocks bound the
supremum on every leaf.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space)
open AngularCutoff.Translated (graphConstant)
open Fourier.ProductL2 (slice slice_eq)
open Massive.Arrays (bulkCost)
open Massive.Multiplier (cost cost_pos)
open Planar.Bands (fixedRealFourier realFourier)
open Sharp (Cutoff kernelConstant kernelConstant_pos slab time xt)
open Sharp.Frame (Basis₂ Leaf Regular Smooth Word words)
open Sharp.Frame.SlabField (coordinate smooth_coordinate)
open Sobolev (Gradient HasWeakGradient axis classicalGradient)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K Λ S T : ℝ}

set_option quotPrecheck false in
local notation "𝓧" => Icc (0:ℝ) T ×ˢ (univ : Set R₂)

/-! ### One slice -/

/-- The values of a `C¹` function are bounded by its `L²` norm and the blocks of its gradient. -/
theorem slice_endpoint (C : Cutoff) {f : R₂ → ℝ} (hf : ContDiff ℝ 1 f) (h₂ : MemLp f 2 volume)
    (hd : MemLp (classicalGradient f) 2 volume) (y : R₂) :
    ‖f y‖ₑ ≤ ENNReal.ofReal (kernelConstant 1) *
      (eLpNorm f 2 volume + fixedRealFourier C (hd.toLp _)) := by
  have hw : HasWeakGradient ⊤ (h₂.toLp f) (hd.toLp _) := by
    have h := FixedFace.Traces.classical_weak hf
    exact ⟨h.1.congr (ae_restrict_of_ae h₂.coeFn_toLp.symm),fun i =>
      (h.2 i).congr (ae_restrict_of_ae h₂.coeFn_toLp.symm) (ae_restrict_of_ae
        (hd.coeFn_toLp.symm.mono fun _ he => congrArg (fun y : Gradient 2 ℝ => y i) he))⟩
  have h := Sharp.MixedL4.real_gradient C hw
  rw [eLpNorm_congr_ae h₂.coeFn_toLp,Lp.enorm_toLp] at h
  refine ((le_iSup (fun y => ‖f y‖ₑ) y).trans_eq
    (RayRepresentatives.length_essential hf.continuous)).trans (h.trans ?_)
  refine mul_le_mul_right (add_le_add le_rfl ?_) _
  exact ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 1)
    fun j => ‖Sharp.realProject C j (hd.toLp _)‖ₑ

/-- The expansion of a coordinate derivative in a frame. -/
theorem coordinate_derivative (e : Basis₂) (D : R₂ →L[ℝ] ℝ) (a : Fin 2) :
    D (axis a) = ∑ b, e.repr (axis a) b * D (e b) := by
  conv_lhs => rw [← e.sum_repr (axis a)]
  simp only [map_sum,map_smul,smul_eq_mul]

/-- The components of the coordinate field `∂_a` in the frame of a leaf. -/
theorem coordinate_list (L : Leaf K) (a b : Fin 2) (t : ℝ) (y : R₂) :
    (L.list (fun y => coordinate a (t,y)) y) (fun _ => b) = (L.e y).repr (axis a) b := by
  have h := Tensor.vector_components (L.e y) (Sharp.Frame.basis a) (fun _ => b) Fin.elim0
  have hi : (words 1 0).symm (fun _ => b) = (fun _ => b,Fin.elim0) :=
    Prod.ext rfl (Subsingleton.elim _ _)
  refine (congrArg (Tensor.components (L.e y) 1 0 (coordinate a (t,y))) hi).trans (h.trans ?_)
  rw [Basis.dualBasis_apply,Planar.LeafSlices.basis_axis]

/-! ### The coordinate fields of a planar family -/

variable (A : Planar.Geometry K T) (hc : A.Coordinates)
include hc

/-- The coordinate fields have length at most K and covariant derivatives of norm at most K in
`L²(dy)` at every time. -/
theorem coordinate_bound (a : Fin 2) : slabBound A (coordinate a) ≤ ENNReal.ofReal K := by
  have hs := A.magnitude_continuous (smooth_coordinate a)
  have hg : Smooth T fun z => Sharp.Frame.spatialGradient (A.P z.1)
      (fun y => coordinate a (z.1,y)) z.2 :=
    (A.toSlab hc.density).smooth_gradient (smooth_coordinate a)
  have h₁ : ⨆ t ∈ Icc 0 T, ⨆ y, ENNReal.ofReal (A.magnitude (coordinate a) (t,y)) ≤
      eLpNorm (A.magnitude (coordinate a)) ⊤ (slab T) := by
    rw [Planar.Geometry.slab_essSup A.time.1 hs]
    refine iSup₂_le fun t ht => iSup_le fun y => ?_
    refine le_iSup₂_of_le (t,y) ⟨ht,mem_univ y⟩ (le_of_eq ?_)
    exact (Real.enorm_of_nonneg (norm_nonneg _)).symm
  have h₂ : ⨆ t ∈ Icc 0 T, eLpNorm (fun y => A.entries (fun z =>
      Sharp.Frame.spatialGradient (A.P z.1) (fun y => coordinate a (z.1,y)) z.2) (t,y)) 2 volume ≤
      xt T 2 ⊤ (A.magnitude fun z => Sharp.Frame.spatialGradient (A.P z.1)
        (fun y => coordinate a (z.1,y)) z.2) := by
    refine iSup₂_le fun t ht => eLpNorm_mono_enorm fun y => ?_
    rw [enorm_eq_self,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm,A.time_max hg y]
    refine le_iSup₂_of_le t ht (le_of_eq ?_)
    exact (enorm_norm _).symm
  refine (add_le_add h₁ h₂).trans (le_trans ?_ hc.vectors)
  exact le_self_add.trans (Finset.single_le_sum (f := fun i =>
    eLpNorm (A.magnitude (coordinate i)) ⊤ (slab T) +
      xt T 2 ⊤ (A.magnitude fun z => Sharp.Frame.spatialGradient (A.P z.1)
        (fun y => coordinate i (z.1,y)) z.2) + xt T 2 ⊤ (A.magnitude (A.Dt (coordinate i))))
          (fun _ _ => zero_le) (Finset.mem_univ a))

theorem coordinate_entry_le (hK : 0 ≤ K) {t : ℝ} (ht : t ∈ Icc 0 T) (y : R₂) (a b : Fin 2) :
    |(A.e t y).repr (axis a) b| ≤ K := by
  have h₁ : ENNReal.ofReal (A.magnitude (coordinate a) (t,y)) ≤ ENNReal.ofReal K := by
    refine le_trans ?_ ((le_self_add).trans (coordinate_bound A hc a))
    exact le_iSup₂_of_le (f := fun t (_ : t ∈ Icc 0 T) =>
      ⨆ y, ENNReal.ofReal (A.magnitude (coordinate a) (t,y))) t ht
        (le_iSup (fun y => ENNReal.ofReal (A.magnitude (coordinate a) (t,y))) y)
  refine (congrArg abs (coordinate_list (A.leaf t ht) a b t y).symm).trans_le ?_
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans ((ENNReal.ofReal_le_ofReal_iff hK).mp h₁)

/-- The gradient in the labels is bounded by the derivatives in the frame. -/
theorem label_gradient_le (hK : 0 ≤ K) {t : ℝ} (ht : t ∈ Icc 0 T) (f : R₂ → ℝ) (y : R₂) :
    ‖classicalGradient f y‖ ≤ 4*K*√(∑ b, fderiv ℝ f y (A.e t y b) ^ 2) := by
  let s := √(∑ b, fderiv ℝ f y (A.e t y b) ^ 2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have h₁ (b : Fin 2) : |fderiv ℝ f y (A.e t y b)| ≤ s := Real.abs_le_sqrt
    (Finset.single_le_sum (f := fun b => fderiv ℝ f y (A.e t y b) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ b))
  have h₂ (a : Fin 2) : ‖fderiv ℝ f y (axis a)‖ ≤ 2*K*s := by
    rw [coordinate_derivative (A.e t y) (fderiv ℝ f y) a,Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h₃ (b : Fin 2) : |(A.e t y).repr (axis a) b * fderiv ℝ f y (A.e t y b)| ≤ K*s := by
      rw [abs_mul]
      exact mul_le_mul (coordinate_entry_le A hc hK ht y a b) (h₁ b) (abs_nonneg _) hK
    refine (Finset.sum_le_sum fun b _ => h₃ b).trans_eq ?_
    rw [Fin.sum_univ_two]
    ring
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Sobolev.gradient_norm_sq,Fin.sum_univ_two]
  have h₃ (a : Fin 2) := pow_le_pow_left₀ (norm_nonneg _) (h₂ a) 2
  have h₄ : 0 ≤ (K*s)^2 := sq_nonneg _
  change ‖fderiv ℝ f y (axis 0)‖ ^ 2 + ‖fderiv ℝ f y (axis 1)‖ ^ 2 ≤ (4*K*s)^2
  nlinarith [h₃ 0,h₃ 1]

end Curvature.Optical.Alignment
