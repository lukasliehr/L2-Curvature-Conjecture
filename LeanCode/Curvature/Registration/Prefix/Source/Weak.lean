import Curvature.Registration.Prefix.Source.Bulk
import Curvature.Registration.Prefix.JetEnergy.Slices
import Curvature.Registration.Prefix.Slots.Size

/-!
# The order-zero endpoint and the higher remainder

The scalar product with any smooth component is controlled by one
fixed-slice Lorentz norm of the whole curvature array. At a positive
order, weak L³ is bounded by the ordinary L³ remainder norm.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Prefix.Source

open Extension.Classical (Choices Setup)
open Family (Base)
open Harmonic (X)
open Commute (Word)
open Jets (sliceFactor)
variable {cfg : Choices} {s : Setup cfg} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀}

theorem weak_of_strong {D : SignedReference s cStar Cext M η} (I : Base W F D)
    {f : I.cap.R.M → ℝ} (hf : Continuous f) : I.scalarWeak3 f ≤ I.scalar3 f := by
  apply eLpNorm_mono_enorm_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet SpatialCap.times from measurableSet_Icc)]
    with t ht
  rw [enorm_eq_self,enorm_eq_self]
  exact Lorentz.weak_three_le _ (label_cont I hf ht).measurable.enorm

variable {A : NormalizedInput s cStar Cext M η} {ι : Type*}
    {P : Family.Registered W F A.toSignedReference ι}
    {j : ℕ} {ηE ME : ℝ} (h : Jets.Setting A P j ηE ME) (i : ι)

include h in
theorem remainder (l : Word) (a b c d : Slot) {f : (P.I i).cap.R.M → ℝ}
    (hf : Continuous f) {B : ℝ≥0∞} (he : (P.I i).scalarWeak3 f ≤ B) :
    Bound (measure (P.I i))
      (fun p => f p * entry (P.I i).cap.R (l ++ [a,b,c,d]) p)
      (B * (sliceFactor F ME * (P.I i).Y (l.length+1))) := by
  let I := P.I i
  refine slice_to_bulk I (hf.mul (entry_cont I.cap.R _ (by simp))) ?_
  rw [Base.scalarWeak3,eLpNorm_exponent_top] at he
  filter_upwards [enorm_ae_le_eLpNormEssSup
    (fun t => Lorentz.weak (I.localVolume t) (fun x => f (I.cap.R.Y (t,x))) 3)
    (volume.restrict SpatialCap.times)] with t ht
  intro hm
  rw [enorm_eq_self] at ht
  have hh := (h.array_bound i l.length t hm).lorentz
  rw [(P.I i).comparison_slice (P.comparison i) t] at hh
  exact (product_slice I hf l a b c d t hm).trans (mul_le_mul' (ht.trans he) hh)

end Curvature.Registration.Prefix.Source
