import Curvature.Weighted.WeakCalculus.Scaling
import Curvature.Weighted.Products.Basic

/-!
# Affine scaling of the Cartesian Sobolev norms

For `st:fd030-3:ae-atlas`, the covariant two-tensor contributes two
powers of the chart scale. Its first derivative contributes one more.
The Jacobian for the three-dimensional volume removes three powers
from the squared L² norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Graph.AEAtlas.Scale
open Weighted
open Sobolev (HasWeakDeriv HasWeakPartial coordinateDirections_length)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U V : Region} {f g : X → E} {c : X} {s : ℝ} {m k : ℕ}

theorem derivative_eq (hs : 0 < s) (hf : LocalSobolev V m f)
    (hφ : MapsTo (fun y => c + s • y) U V)
    (he : ∀ y ∈ U, g y = s^(2+k) • f (c+s • y)) (a : JetIndex m) :
    derivative U a.val g =ᵐ[vol U]
      (s^(2+k+degree a.val)) • (fun y => derivative V a.val f (c+s • y)) := by
  have hd := HasWeakDeriv.smul
    (weak_dilate c hs hf.localL2 (hf.derivative_local a) (hf.weak a)) (s^(2+k))
  rw [coordinateDirections_length] at hd
  have hU : U ≤ dilated V c s := hφ
  apply derivative_unique
  refine HasWeakDeriv.congr (hd.restrict hU) ?_ ?_
  · exact (ae_restrict_mem U.isOpen.measurableSet).mono fun y hy => (he y hy).symm
  · exact .of_forall fun y => by rw [Pi.smul_apply,pow_add s (2+k) (degree a.val),← smul_smul]; rfl

theorem norm_eq (hs : 0 < s) (hf : LocalSobolev V m f)
    (hφ : MapsTo (fun y => c + s • y) U V)
    (he : ∀ y ∈ U, g y = s^(2+k) • f (c+s • y)) (a : JetIndex m) :
    eLpNorm (derivative U a.val g) 2 (vol U) =
      ENNReal.ofReal (s^(k+degree a.val)*√s) *
        eLpNorm (derivative V a.val f) 2
          (volume.restrict ((fun y => c+s • y) '' (U : Set X))) := by
  rw [eLpNorm_congr_ae (derivative_eq hs hf hφ he a),eLpNorm_const_smul,
    Real.enorm_of_nonneg (by positivity)]
  have hi : eLpNorm (fun y => derivative V a.val f (c+s • y)) 2 (vol U) ^ 2 =
      ENNReal.ofReal ((s^3)⁻¹) * eLpNorm (derivative V a.val f) 2
          (volume.restrict ((fun y => c+s • y) '' (U : Set X))) ^ 2 := by
    rw [eLpNorm_two_sq]
    have hd := dilation_lintegral volume c hs (U : Set X) (fun x => ‖derivative V a.val f x‖ₑ ^ 2)
    rw [hd]
    simp only [X,Sobolev.Domain,finrank_euclideanSpace_fin]
    congr 1
    simpa using (eLpNorm_nnreal_pow_eq_lintegral (f := derivative V a.val f)
      (μ := volume.restrict ((fun y => c+s • y) '' (U : Set X))) (p := 2) two_ne_zero).symm
  have hsq {a b : ℝ≥0∞} (heq : a^2 = b^2) : a = b :=
    le_antisymm (le_of_sq_eNorm heq.le) (le_of_sq_eNorm heq.ge)
  apply hsq
  rw [mul_pow,mul_pow,hi,← mul_assoc,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [mul_pow,Real.sq_sqrt hs.le,add_assoc,pow_add]
  field_simp

def factor (s : ℝ) (k m : ℕ) := (s+1)^(k+m)*√s

theorem factor_nonneg (hs : 0 < s) (k m : ℕ) : 0 ≤ factor s k m := by
  unfold factor
  positivity

theorem bound (hs : 0 < s) (hf : LocalSobolev V m f)
    (hφ : MapsTo (fun y => c + s • y) U V)
    (he : ∀ y ∈ U, g y = s^(2+k) • f (c+s • y)) :
    unweightedNorm U m g ≤ ENNReal.ofReal (factor s k m) * unweightedNorm V m f := by
  apply le_of_sq_eNorm
  rw [mul_pow,unweightedNorm_sq,unweightedNorm_sq,unweightedSq,unweightedSq,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← mul_pow,norm_eq hs hf hφ he]
  refine pow_le_pow_left₀ zero_le (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
    (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hφ.image_subset))) _
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ hs.le (le_add_of_nonneg_right zero_le_one) _).trans
      (pow_le_pow_right₀ (by linarith) (Nat.add_le_add_left (mem_indices.mp a.property) k)))
    (Real.sqrt_nonneg _)

end Curvature.Graph.AEAtlas.Scale
