import Curvature.Aggregation.AssembledError.Coarea
import Curvature.Aggregation.SpectralSum.Gradients
import Curvature.Aggregation.SpectralSum.Measures

/-!
# Own norms of scalar amplitudes and the coarea bound

For Lemma `st:fd147-1:tensor-annuli`. A smooth real scalar amplitude `z` with a bound for its norm
`‖z‖_own` on the level faces is recorded by `Own z G`. These bounds add, and they can be multiplied
by bounded smooth factors. Since `b ≤ 2`, the coarea lemma gives
`‖A_zg‖₀ ≤ 4π‖z‖_own‖λg‖_sp`, and a bound for all powers of `b - 1` persists after multiplication
of the amplitude by `b` or `b⁻¹`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open AssembledError (fixed_lapse_coarea fixed_continuous fixed_amplitude faceNorm_fixed)
open Spectral hiding annulus
open SpectralSum
open Strichartz (inversePower radialPower)
open TensorCoarea (LevelSlab moment ofPhase ofPhase_b ofPhase_faceNorm ofPhase_flat)

variable {c : Extension.Classical.Choices} {B : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters B}

namespace SignedPrefix

variable {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)
    {z w : ℝ × Space → Sphere → ℝ} {G H δ A : ℝ} {h : Space → ℂ}

/-! ### Bounds on the faces -/

theorem face_slab (v : ℝ) (θ : Sphere) : ∀ᵐ x ∂X.faceMeasure v θ, x ∈ closedSlab S :=
  Optical.PhaseSlab.OpticalSlab.face_mem (Q := X.opticalSlab) v θ

theorem face_aesm {f : ℝ × Space → ℝ} (hf : ContinuousOn f (closedSlab S)) (v : ℝ) (θ : Sphere) :
    AEStronglyMeasurable f (X.faceMeasure v θ) := by
  have h : (X.faceMeasure v θ).restrict (closedSlab S) = X.faceMeasure v θ :=
    Measure.restrict_eq_self_of_ae_mem (X.face_slab v θ)
  rw [← h]
  exact (hf.aemeasurable (slab_measurable S)).aestronglyMeasurable

/-- A smooth scalar amplitude with `‖z‖_own ≤ G`. -/
structure Own (z : ℝ × Space → Sphere → ℝ) (G : ℝ) : Prop where
  smooth : SmoothAmp S z
  nonneg : 0 ≤ G
  le : X.ownNorm (fun x θ => ‖z x θ‖ₑ) ≤ ENNReal.ofReal G

namespace Own

variable {X}

theorem face (h : X.Own z G) (v : ℝ) (θ : Sphere) :
    eLpNorm (fun x => z x θ) 2 (X.faceMeasure v θ) ≤ ENNReal.ofReal G := by
  have h1 := (le_iSup (fun θ => X.opticalSlab.ownNorm 2 θ fun x => ‖z x θ‖ₑ) θ).trans h.le
  have h2 := (le_iSup (fun v => eLpNorm (fun x => ‖z x θ‖ₑ) 2 (X.faceMeasure v θ)) v).trans h1
  rwa [eLpNorm_enorm] at h2

theorem of_face (hz : SmoothAmp S z) (hG : 0 ≤ G) (h : ∀ v θ,
    eLpNorm (fun x => z x θ) 2 (X.faceMeasure v θ) ≤ ENNReal.ofReal G) : X.Own z G :=
  ⟨hz,hG,iSup_le fun θ => iSup_le fun v => (eLpNorm_enorm _).trans_le (h v θ)⟩

/-- A smooth amplitude which is dominated on the slab. -/
theorem of_le {F : ℝ × Space → Sphere → ℝ} (hz : SmoothAmp S z) (hG : 0 ≤ G)
    (hF : X.ownNorm (fun x θ => ‖F x θ‖ₑ) ≤ ENNReal.ofReal G)
    (h : ∀ x : ℝ × Space, x.1 ∈ Icc 0 S → ∀ θ, |z x θ| ≤ |F x θ|) : X.Own z G := by
  refine ⟨hz,hG,(iSup_mono fun θ => iSup_mono fun v => ?_).trans hF⟩
  refine eLpNorm_mono_enorm_ae ((X.face_slab v θ).mono fun x hx => ?_)
  rw [enorm_eq_self,enorm_eq_self]
  exact enorm_le_iff_norm_le.mpr (h x hx.1 θ)

theorem mono (hz : X.Own z G) (h : G ≤ H) : X.Own z H :=
  ⟨hz.smooth,hz.nonneg.trans h,hz.le.trans (ENNReal.ofReal_le_ofReal h)⟩

theorem congr (hz : X.Own z G) (h : ∀ x : ℝ × Space, x.1 ∈ Icc 0 S → ∀ θ, w x θ = z x θ) :
    X.Own w G := by
  refine .of_face (hz.smooth.congr h) hz.nonneg fun v θ => ?_
  rw [eLpNorm_congr_ae ((X.face_slab v θ).mono fun x hx => h x hx.1 θ)]
  exact hz.face v θ

/-- The product with a bounded smooth factor. -/
theorem mul {a : ℝ × Space → Sphere → ℝ} (ha : SmoothAmp S a) (hA : 0 ≤ A)
    (hb : ∀ x : ℝ × Space, x.1 ∈ Icc 0 S → ∀ θ, |a x θ| ≤ A) (hz : X.Own z G) :
    X.Own (fun x θ => a x θ * z x θ) (A * G) := by
  refine .of_face (ha.mul hz.smooth) (mul_nonneg hA hz.nonneg) fun v θ => ?_
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := A) (g := fun x => z x θ)
    ((X.face_slab v θ).mono fun x hx => ?_) 2).trans ?_
  · rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hb x hx.1 θ) (abs_nonneg _)
  · rw [ENNReal.ofReal_mul hA]
    exact mul_le_mul' le_rfl (hz.face v θ)

theorem add (hz : X.Own z G) (hw : X.Own w H) : X.Own (fun x θ => z x θ + w x θ) (G + H) := by
  refine .of_face (hz.smooth.add hw.smooth) (add_nonneg hz.nonneg hw.nonneg) fun v θ => ?_
  refine (eLpNorm_add_le (X.face_aesm (hz.smooth.at_angle θ).continuousOn v θ)
    (X.face_aesm (hw.smooth.at_angle θ).continuousOn v θ) one_le_two).trans ?_
  rw [ENNReal.ofReal_add hz.nonneg hw.nonneg]
  exact add_le_add (hz.face v θ) (hw.face v θ)

theorem neg (hz : X.Own z G) : X.Own (fun x θ => -z x θ) G := by
  refine .of_face hz.smooth.neg hz.nonneg fun v θ => ?_
  exact (eLpNorm_neg (fun x => z x θ) 2 _).trans_le (hz.face v θ)

variable (X) in
theorem zero : X.Own (fun _ _ => 0) 0 :=
  .of_face (.const 0) le_rfl fun v θ => by
    rw [eLpNorm_zero']
    exact zero_le

theorem sum {ι : Type*} (s : Finset ι) {z : ι → ℝ × Space → Sphere → ℝ} {G : ι → ℝ}
    (hz : ∀ i ∈ s, X.Own (z i) (G i)) : X.Own (fun x θ => ∑ i ∈ s, z i x θ) (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .zero X
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hz i (Finset.mem_insert_self i s)).add
      (ih fun k hk => hz k (Finset.mem_insert_of_mem hk))

theorem finite (hz : X.Own z G) : X.ownNorm (fun x θ => ‖z x θ‖ₑ) ≠ ⊤ :=
  (hz.le.trans_lt ENNReal.ofReal_lt_top).ne

end Own

/-! ### Scalar outputs -/

/-- The output `A_zh` of a real scalar amplitude `z`. -/
def out (z : ℝ × Space → Sphere → ℝ) (h : Space → ℂ) : ℝ × Space → ℂ :=
  X.synth (fun x θ => (z x θ : ℂ)) h

theorem out_congr {g : Space → ℂ} (hg : h =ᵐ[volume] g) (z : ℝ × Space → Sphere → ℝ) :
    X.out z h = X.out z g := X.synth_congr hg _

theorem out_amplitude {x : ℝ × Space} (hz : ∀ θ, z x θ = w x θ) (h : Space → ℂ) :
    X.out z h x = X.out w h x :=
  X.synth_amplitude (fun θ => congrArg Complex.ofReal (hz θ)) h

/-- The optical slab of the phase as a slab with level sets. -/
def levels : LevelSlab (Icc 0 S) Space Space := ofPhase X.phase

omit X in
theorem enorm_cast (r : ℝ) : ‖(r : ℂ)‖ₑ = ‖r‖ₑ := by
  rw [← ofReal_norm,← ofReal_norm,Complex.norm_real]

omit X in
theorem amp_section (hz : SmoothAmp S z) :
    LevelSlab.FixedSection (Icc 0 S) univ fun x θ => (z x θ : ℂ) :=
  fixed_continuous (a := fun x θ => (z x θ : ℂ)) hz.ofReal.continuousOn

theorem levels_own (hz : SmoothAmp S z) :
    X.levels.faceNorm univ (fun x θ => ‖(z x θ : ℂ)‖ₑ) = X.ownNorm fun x θ => ‖z x θ‖ₑ := by
  have h1 := (fixed_amplitude X.levels (amp_section hz)).borel
  rw [← faceNorm_fixed (D := X.levels) (a := fun x θ => (z x θ : ℂ))]
  refine (ofPhase_faceNorm X.phase h1).trans ?_
  rw [iSup_comm]
  refine iSup_congr fun θ => iSup_congr fun v => ?_
  rw [iSup_pos (mem_univ θ)]
  refine eLpNorm_congr_enorm_ae ((X.face_slab v θ).mono fun x hx => ?_)
  rw [enorm_eq_self,enorm_eq_self]
  exact (LevelSlab.length_eq (fun (p : LevelSlab.Slab (Icc 0 S) Space) θ => (z p θ : ℂ))
    ⟨x,hx⟩ θ).trans (enorm_cast _)

section Coarea

variable (hz : SmoothAmp S z) (h₁ : Integrable h volume)
    (h₂ : MemLp (fun ξ : Space => ‖ξ‖ • h ξ) 2 volume)
include hz h₁ h₂

/-- `‖A_zh‖₀ ≤ 4π‖z‖_own‖λh‖_sp`. -/
theorem out_coarea : eLpNorm (X.out z h) 2 X.dV₀ ≤
    ENNReal.ofReal (4 * Real.pi) * X.ownNorm (fun x θ => ‖z x θ‖ₑ) * moment h := by
  have hB : ∀ t ∈ Icc 0 S, ∀ x θ, X.levels.b (t,x) θ ≤ 2 := fun t ht x θ =>
    (ofPhase_b X.phase ht x).trans_le (X.lapse_near (x := (t,x)) ht θ).2.2
  have H := (fixed_lapse_coarea X.levels (amp_section hz) hB h₁ h₂).2.2.1
  have h4 : 2 * Real.pi * √(2*2) = 4 * Real.pi := by
    rw [Real.sqrt_mul_self zero_le_two]
    ring
  rw [X.levels_own hz,h4,show X.levels.flatVolume = X.dV₀ from ofPhase_flat X.phase] at H
  exact H

/-- The powers `b^{±1}` with the constant `(1-κ)⁻¹ ≤ 2`, `κ = 1/64`. -/
theorem out_lapse (hf : X.ownNorm (fun x θ => ‖z x θ‖ₑ) ≠ ⊤) {Q : ℝ} (hQ : 0 ≤ Q)
    (h0 : ∀ m : ℕ, eLpNorm (X.out (fun x θ => (X.b x θ - 1) ^ m * z x θ) h) 2 X.dV₀ ≤
      ENNReal.ofReal (Q * (1/64) ^ m)) (m : ℕ) :
    eLpNorm (X.out (fun x θ => X.b x θ * ((X.b x θ - 1) ^ m * z x θ)) h) 2 X.dV₀ ≤
        ENNReal.ofReal (2 * (Q * (1/64) ^ m)) ∧
      eLpNorm (X.out (fun x θ => (X.b x θ)⁻¹ * ((X.b x θ - 1) ^ m * z x θ)) h) 2 X.dV₀ ≤
        ENNReal.ofReal (2 * (Q * (1/64) ^ m)) := by
  have hb : ∀ t ∈ Icc 0 S, ∀ x θ, X.levels.b (t,x) θ = X.b (t,x) θ := fun t ht x θ =>
    ofPhase_b X.phase ht x
  have hB : ∀ t ∈ Icc 0 S, ∀ x θ, X.levels.b (t,x) θ ≤ 2 := fun t ht x θ =>
    (hb t ht x θ).trans_le (X.lapse_near (x := (t,x)) ht θ).2.2
  have hκ : ∀ t ∈ Icc 0 S, ∀ x θ, |X.levels.b (t,x) θ - 1| ≤ 1/64 := fun t ht x θ => by
    rw [hb t ht x θ]
    exact (X.lapse_near (x := (t,x)) ht θ).1.trans (by norm_num)
  have hfl : X.levels.flatVolume = X.dV₀ := ofPhase_flat X.phase
  have key (F : ℝ × Space → Sphere → ℂ) (w : ℝ × Space → Sphere → ℝ)
      (hF : ∀ x : ℝ × Space, x.1 ∈ Icc 0 S → ∀ θ, F x θ = (w x θ : ℂ)) :
      eLpNorm (fun x => synthesis (X.levels.phase x) (F x) h) 2 X.levels.flatVolume =
        eLpNorm (X.out w h) 2 X.dV₀ := by
    rw [hfl]
    refine eLpNorm_congr_ae (X.flat_mem.mono fun x hx => ?_)
    have h3 : F x = fun θ => (w x θ : ℂ) := funext (hF x hx)
    change synthesis (X.levels.phase x) (F x) h = _
    rw [h3]
    rfl
  have H := (fixed_lapse_coarea X.levels (amp_section hz) hB h₁ h₂).2.2.2
    (1/64) Q (by norm_num) hκ (by rw [X.levels_own hz]; exact hf) hQ fun m => by
      refine (key _ (fun x θ => (X.b x θ - 1) ^ m * z x θ) fun x hx θ => ?_).trans_le (h0 m)
      rw [show X.levels.b x θ = X.b x θ from hb x.1 hx x.2 θ,smul_eq_mul,Complex.ofReal_mul]
  have hc : (1 - 1/64 : ℝ)⁻¹ * (Q * (1/64) ^ m) ≤ 2 * (Q * (1/64) ^ m) :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  constructor
  · refine le_trans (le_of_eq ?_) ((H m 1 (by simp)).trans (ENNReal.ofReal_le_ofReal hc))
    refine (key _ (fun x θ => X.b x θ * ((X.b x θ - 1) ^ m * z x θ)) fun x hx θ => ?_).symm
    rw [show X.levels.b x θ = X.b x θ from hb x.1 hx x.2 θ,smul_eq_mul,zpow_one,← mul_assoc,
      ← Complex.ofReal_mul]
  · refine le_trans (le_of_eq ?_) ((H m (-1) (by simp)).trans (ENNReal.ofReal_le_ofReal hc))
    refine (key _ (fun x θ => (X.b x θ)⁻¹ * ((X.b x θ - 1) ^ m * z x θ)) fun x hx θ => ?_).symm
    rw [show X.levels.b x θ = X.b x θ from hb x.1 hx x.2 θ,smul_eq_mul,zpow_neg_one,← mul_assoc,
      ← Complex.ofReal_mul]

end Coarea

end SignedPrefix

/-! ### Data on a shell -/

namespace SpectralSum

variable {δ A : ℝ} {h : Space → ℂ}

theorem band_moment (d : Datum (band δ A) h) :
    MemLp (fun ξ : Space => ‖ξ‖ • h ξ) 2 volume ∧
      moment h ≤ ENNReal.ofReal A * eLpNorm h 2 volume := by
  have h1 : (fun ξ : Space => ‖ξ‖ • h ξ) = radialPower 1 h := funext fun ξ => by
    rw [radialPower,pow_one,Complex.real_smul]
  have h2 := radial_band d 1
  rw [pow_one] at h2
  exact ⟨h1 ▸ h2.1.square,(congrArg (eLpNorm · 2 volume) h1).trans_le h2.2⟩

theorem inverse_moment (hδ : 0 < δ) (d : Datum (band δ A) h) :
    MemLp (fun ξ : Space => ‖ξ‖ • inversePower 1 h ξ) 2 volume ∧
      moment (inversePower 1 h) ≤ eLpNorm h 2 volume := by
  refine ⟨(band_moment (inverse_band hδ d 1).1).1,eLpNorm_mono fun ξ => ?_⟩
  rw [inversePower,pow_one,norm_smul,norm_mul,norm_inv,Complex.norm_real,norm_norm,← mul_assoc]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  by_cases hξ : ‖ξ‖ = 0
  · rw [hξ,zero_mul]
    exact zero_le_one
  · rw [mul_inv_cancel₀ hξ]

/-- Multiplication by `λ` undoes the division, for a datum which vanishes at the origin. -/
theorem radial_inverse (hδ : 0 < δ) (d : Datum (band δ A) h) :
    radialPower 1 (inversePower 1 h) = h := funext fun ξ => by
  by_cases hξ : ξ ∈ band δ A
  · have h1 : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hδ.trans_le hξ.1).ne'
    rw [radialPower,inversePower,pow_one,mul_inv_cancel_left₀ h1]
  · rw [radialPower,inversePower,d.off ξ hξ,mul_zero,mul_zero]

end SpectralSum

end Curvature.Aggregation
