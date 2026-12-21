import Curvature.Registration.Prefix.JetEnergy.Slices
import Curvature.Registration.Prefix.JetEnergy.Variation
import Curvature.Registration.Prefix.Budgets.Smooth

/-!
# All ambient components on one slice

Part 19, `jet:energy`, end of Step 1. Restrict (C9) to the cut,
lower six to three by Hölder against one, then multiply by the
order-q array in L⁶. The factor only uses the fixed radii, metric
comparison, scalar estimate and maximal order.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration

open Extension.Classical (Choices Setup)
open Harmonic (X)
open Regional.Background (scalar_holder triples)
open ScalarRegion (partialLength)

namespace Prefix.Jets

def volumeFactor (F : FamilyConstants) (a : ℝ) :=
  (ENNReal.ofReal (F.Λ^(3/2:ℝ)) * volume (ball (0:X) F.R₂)) ^ a

theorem volumeFactor_lt_top (F : FamilyConstants) {a : ℝ} (ha : 0 ≤ a) :
    volumeFactor F a < ⊤ :=
  ENNReal.rpow_lt_top_of_nonneg ha
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top).ne

def rank (j : ℕ) := ((4+j : ℕ) : ℝ≥0∞)

def derivativeFactor (F : FamilyConstants) (ME : ℝ) (j : ℕ) :=
  1 + rank j * (volumeFactor F (1/6) * sliceFactor F ME)

theorem derivativeFactor_lt_top (F : FamilyConstants) (ME : ℝ) (j : ℕ) :
    derivativeFactor F ME j < ⊤ := by
  have h := volumeFactor_lt_top F (by norm_num : (0:ℝ) ≤ 1/6)
  have he := sliceFactor_lt_top F ME
  unfold derivativeFactor rank
  finiteness

end Prefix.Jets

open Prefix.Jets (volumeFactor sliceFactor derivativeFactor)
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀}

namespace Family.Base

variable {A : SignedReference s cStar Cext M η} (I : Base W F A)

def onSlice (f : I.cap.R.M → ℝ) (t : ℝ) (x : X) := f (I.cap.R.Y (t,x))

def sliceLp (p : ℝ≥0∞) (f : I.cap.R.M → ℝ) (t : ℝ) :=
  eLpNorm (I.onSlice f t) p (I.cut.sliceMeasure t)

theorem slice_cont {f : I.cap.R.M → ℝ} (hf : Continuous f) {t : ℝ} (ht : t ∈ I.cut.J) :
    Continuous (I.onSlice f t) :=
  hf.comp (I.cap.R.Y_continuous.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨I.time_sub ht,trivial⟩))

theorem slice_lower {f : I.cap.R.M → ℝ} (hf : Continuous f) {t : ℝ} (ht : t ∈ I.cut.J)
    {b : ℝ≥0∞} (hb : 3 ≤ b) :
    I.sliceLp 3 f t ≤ I.sliceLp b f t * volumeFactor F (1/3 - 1/b.toReal) := by
  unfold sliceLp
  rw [I.slice_eq]
  have hs : I.cut.pieces t ⊆ ball (0:X) F.R₂ := fun x hx => I.O_ball (z := (t,x)) hx.1
  simpa only [ENNReal.toReal_ofNat] using! I.coord.lower_norm (I.time_sub ht) hs
    (I.slice_cont hf ht).aestronglyMeasurable (by norm_num : (0:ℝ≥0∞) < 3) hb

theorem connection_six (C : I.Configuration) {t : ℝ} (ht : t ∈ I.cut.J) :
    I.sliceLp 6 (I.cap.R.arrayLength I.cap.R.C.A) t ≤ 1 := by
  have he : I.onSlice (I.cap.R.arrayLength I.cap.R.C.A) t =ᵐ[I.cut.sliceMeasure t]
      fun x => I.coord.length (t,x) :=
    (I.cut.ae_slice t).mono fun _ hx =>
      (Family.connection_length _ _ _ (I.comparison_inside hx.1)).symm
  rw [sliceLp,eLpNorm_congr_ae he,I.slice_eq]
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono
    (fun x hx => I.O_ball (z := (t,x)) hx.1) le_rfl)).trans
    ((C.small t (I.time_sub ht)).trans ((ENNReal.ofReal_le_ofReal I.size.2).trans_eq
      ENNReal.ofReal_one))

theorem connection_three (C : I.Configuration) {t : ℝ} (ht : t ∈ I.cut.J) :
    I.sliceLp 3 (I.cap.R.arrayLength I.cap.R.C.A) t ≤ volumeFactor F (1/6) := by
  have hh := I.slice_lower I.cap.R.full_smooth.cont ht (by norm_num : (3:ℝ≥0∞) ≤ 6)
  norm_num at hh
  exact hh.trans (mul_le_of_le_one_left' (I.connection_six C ht))

theorem partial_size (q : ℕ) {t : ℝ} (ht : t ∈ I.cut.J) :
    I.sliceLp 2 (partialLength I.cap.R.C (I.cap.R.w q)) t ≤ I.Y (q+1) := by
  refine le_trans ?_ (I.energy_le_Y q)
  refine le_trans ?_ (I.sup_eLpNorm (partialLength I.cap.R.C (I.cap.R.w q)) 2).symm.le
  exact le_iSup_of_le (⟨t,ht⟩ : I.cut.J) le_rfl

theorem jet_size (C : I.Configuration) (q : ℕ) (p : ℝ≥0∞) (t : ℝ) :
    eLpNorm (fun x => I.jetArray q (t,x)) p ((I.coord.μ t).restrict (C.setting.region.cut t)) =
      I.sliceLp p (Regional.length I.cap.R (I.cap.R.W q)) t := by
  rw [I.comparison_slice,← eLpNorm_norm]
  exact eLpNorm_congr_ae (.of_forall fun x => I.array_length q (t,x))

end Family.Base

namespace Prefix.Jets.Setting

variable {A : NormalizedInput s cStar Cext M η} {ι : Type*}
    {P : Family.Registered W F A.toSignedReference ι}
    {j : ℕ} {ηE ME : ℝ} (h : Setting A P j ηE ME) (i : ι)

include h

theorem jet_six (q : ℕ) {t : ℝ} (ht : t ∈ (P.I i).cut.J) :
    (P.I i).sliceLp 6 (Regional.length (P.I i).cap.R ((P.I i).cap.R.W q)) t ≤
      sliceFactor F ME * (P.I i).Y (q+1) :=
  ((P.I i).jet_size (P.comparison i) q 6 t).symm.trans_le (h.array_bound i q t ht).six

theorem slice {q : ℕ} (hq : q+1 ≤ j) (t : ℝ) (ht : t ∈ (P.I i).cut.J) :
    eLpNorm (fun x => (P.I i).jetArray (q+1) (t,x)) 2
      (((P.I i).coord.μ t).restrict ((P.comparison i).setting.region.cut t)) ≤
      derivativeFactor F ME j * (P.I i).Y (q+1) := by
  let I := P.I i
  let R := I.cap.R
  let z := Regional.length R (R.W q)
  let a := R.arrayLength R.C.A
  let u := partialLength R.C (R.w q)
  let d := ((4+q : ℕ) : ℝ)
  let g (x : X) := I.onSlice a t x * I.onSlice z t x
  have hu := I.slice_cont (R.partial_continuous q) ht
  have ha := I.slice_cont R.full_smooth.cont ht
  have hz := I.slice_cont (R.length_continuous q) ht
  have hg : Continuous g := ha.mul hz
  have hm (x : X) : ‖I.jetArray (q+1) (t,x)‖ ≤ (I.onSlice u t + d • g) x := by
    rw [I.array_length]
    exact (R.derivative_le q _).trans_eq (by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      g,Family.Base.onSlice,d,a,u,z,mul_assoc])
  rw [I.comparison_slice]
  refine (eLpNorm_mono_real hm).trans ((eLpNorm_add_le (g := d • g) hu.aestronglyMeasurable
    (hg.const_smul d).aestronglyMeasurable (by norm_num)).trans ?_)
  rw [eLpNorm_const_smul,Real.enorm_of_nonneg (by unfold d; positivity),derivativeFactor,
    add_mul,one_mul,mul_assoc (rank j),mul_assoc (volumeFactor F _)]
  have he : ENNReal.ofReal d ≤ rank j := by
    unfold d rank
    rw [ENNReal.ofReal_natCast]
    exact Nat.cast_le.mpr (by omega)
  letI := (triples 2).2.1
  exact add_le_add (I.partial_size q ht)
    (mul_le_mul' he ((scalar_holder ha.aestronglyMeasurable hz.aestronglyMeasurable).trans
      (mul_le_mul' (I.connection_three (P.comparison i) ht) (h.jet_six i q ht))))

end Prefix.Jets.Setting
end Curvature.Registration
