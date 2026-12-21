import Curvature.Registration.Prefix.Source.Components
import Curvature.Registration.Prefix.Source.Finite
import Curvature.Registration.Prefix.JetEnergy.Array
import Curvature.Analysis.Lorentz.Product

/-!
# The scalar remainder on the closed slab

For Step 4 of `jet:source`, use the weak bound on a fixed slice.
An ordinary L³ bound also supplies this weak bound, by Chebyshev.
The coarea formula on the actual member integrates the resulting
square estimate over the unit interval with the lapse at most one.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Prefix.Source

open Extension.Classical (Choices Setup)
open Family (Base)
open Harmonic (X)
open Commute (Word)
variable {cfg : Choices} {s : Setup cfg} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {D : SignedReference s cStar Cext M η}
    (I : Base W F D)

abbrev measure := I.cap.R.dV.restrict I.D

theorem slice_to_bulk {f : I.cap.R.M → ℝ} (hf : Continuous f) {B : ℝ≥0∞}
    (h : ∀ᵐ t ∂volume.restrict SpatialCap.times, t ∈ I.cut.J →
      eLpNorm (fun x => f (I.cap.R.Y (t,x))) 2 (I.cut.sliceMeasure t) ≤ B) :
    Bound (measure I) f B := by
  refine ⟨hf,Regional.le_of_square ?_⟩
  rw [measure,I.bulk_eLpNorm,Regional.two_square]
  have he := I.chart_integral (hf.measurable.enorm.pow_const 2)
  change (∫⁻ p, ‖f (I.cap.R.Y p)‖ₑ ^ 2 ∂I.cut.bulkMeasure) ≤ B ^ 2
  rw [he]
  refine le_trans (b := ∫⁻ _ in SpatialCap.times, B^2) (lintegral_mono_ae ?_) ?_
  · filter_upwards [h] with t ht
    by_cases hm : t ∈ I.cut.J
    · refine le_trans ?_ (pow_le_pow_left' (ht hm) 2)
      rw [Regional.two_square]
      refine lintegral_mono fun x => mul_le_of_le_one_right' ?_
      exact (ENNReal.ofReal_le_ofReal (I.cap.R.cartan.lapse_le (I.cap.R.Y (t,x)))).trans_eq
        ENNReal.ofReal_one
    · rw [I.slice_outside hm,lintegral_zero_measure]
      exact zero_le
  · rw [setLIntegral_const,SpatialCap.times,Real.volume_Icc]
    simp

theorem slice_restrict (t : ℝ) :
    I.cut.sliceMeasure t ≤ I.localVolume t := by
  rw [I.slice_eq]
  exact Measure.restrict_mono (fun x hx => I.O_ball (z := (t,x)) hx.1) le_rfl

theorem weak_restrict (t : ℝ) (f : X → ℝ) :
    Lorentz.weak (I.cut.sliceMeasure t) f 3 ≤ Lorentz.weak (I.localVolume t) f 3 :=
  iSup_mono fun r => iSup_mono fun _ => mul_le_mul_right
    (Lorentz.rearrangement_mono_of_distribution
      (show Lorentz.distribution (I.cut.sliceMeasure t) f ≤
        Lorentz.distribution (I.localVolume t) f from fun _ => slice_restrict I t _) r) _

theorem label_cont {f : I.cap.R.M → ℝ} (hf : Continuous f) {t : ℝ}
    (ht : t ∈ SpatialCap.times) : Continuous (fun x => f (I.cap.R.Y (t,x))) :=
  hf.comp (I.cap.R.Y_continuous.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨ht,trivial⟩))

theorem length_cont (q : ℕ) : Continuous (Regional.length I.cap.R (I.cap.R.W q)) := by
  rw [show Regional.length I.cap.R (I.cap.R.W q) = _ from (funext (I.cap.R.w_length q)).symm]
  exact (continuous_finsetSum _ fun i _ =>
    ((I.cap.R.w_smooth q i).mdifferentiable.continuous.pow 2)).sqrt

theorem product_slice {f : I.cap.R.M → ℝ} (hf : Continuous f)
    (l : Word) (a b c d : Slot) (t : ℝ) (ht : t ∈ I.cut.J) :
    eLpNorm (fun x => f (I.cap.R.Y (t,x)) *
      entry I.cap.R (l ++ [a,b,c,d]) (I.cap.R.Y (t,x))) 2 (I.cut.sliceMeasure t) ≤
    Lorentz.weak (I.localVolume t) (fun x => f (I.cap.R.Y (t,x))) 3 *
      Lorentz.two (I.cut.sliceMeasure t) (fun x => I.jetArray l.length (t,x)) 6 := by
  letI : IsFiniteMeasure (I.cut.sliceMeasure t) := by
    refine ⟨?_⟩
    rw [ScalarRegion.CutData.sliceMeasure,Measure.restrict_apply_univ]
    exact I.cut.pieces_finite _
  have hm : Measurable (fun x => ‖I.jetArray l.length (t,x)‖ₑ) := by
    simp_rw [← ofReal_norm,I.array_length]
    exact (label_cont I (length_cont I _) (I.time_sub ht)).measurable.ennreal_ofReal
  refine le_trans (Lorentz.product_bound (label_cont I hf (I.time_sub ht)).measurable.enorm hm ?_)
    (mul_le_mul_left (weak_restrict I t _) _)
  filter_upwards with x
  rw [enorm_mul]
  refine mul_le_mul_right (enorm_le_iff_norm_le.mpr ?_) _
  rw [Real.norm_eq_abs,I.array_length]
  exact entry_bound ..

end Curvature.Registration.Prefix.Source
