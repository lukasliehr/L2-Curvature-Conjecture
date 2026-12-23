import Curvature.Optical.FixedFace.Ordinary.Preliminary
import Curvature.Optical.FixedFace.Ordinary.Quotient

/-!
# Absorption of the section gradients on an ordinary face

For `st:first-optical:fixed-ordinary:energy`. Let X be the sum of the bulk norms of `∇χ` and `∇ζ`.
The transport of `d_Pτ` and μ has a factor of ray norm h in front of X, and the section Hodge
estimate for ζ and `χ̂` returns `X ≲ η+hX`. For small h this gives `X ≲ η`.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section

namespace Curvature.Optical.FixedFace

open Bel (ChartPoint)
open Planar (Base strip)
open PlaneEnergy (rayNorm)
open Sharp.Frame (SlabField Smooth)

namespace Datum

variable {K Λ : ℝ} (d : Datum K Λ)

/-- The section derivatives of χ and ζ in the bulk. -/
def slopes : ℝ≥0∞ :=
  d.plane.bulk (d.plane.gradient d.shear) 2 + d.plane.bulk (d.plane.gradient d.torsion) 2

/-- The bound before the absorption. -/
def total : ℝ≥0∞ := d.source + d.slopes

/-- The bound with the factor h in front of the section derivatives. -/
def absorbed : ℝ≥0∞ := d.source + d.small * d.slopes

def massField : SlabField 0 0 := d.C.onFace d.v d.C.mass
def incoming : SlabField 0 2 := d.C.incomingField d.v
def free : SlabField 0 2 := d.C.shearFree d.v
def traceSlope : SlabField 0 1 := d.C.sectionGradient d.v d.C.tau

theorem mass_smooth : Smooth d.s d.massField := d.C.onFace_smooth d.v d.face.time d.C.mass_smooth
theorem incoming_smooth : Smooth d.s d.incoming := d.C.incomingField_smooth d.v d.face.time
theorem free_smooth : Smooth d.s d.free := d.C.shearFree_smooth d.v d.face.time
theorem traceSlope_smooth : Smooth d.s d.traceSlope :=
  d.C.sectionGradient_smooth d.v d.face.time d.C.tau_smooth

theorem slope_length {z : Base} (hz : z ∈ strip d.s) :
    d.plane.length (d.plane.gradient d.trace) z = d.plane.length d.traceSlope z :=
  d.C.slope_length d.v d.face.time d.C.tau_smooth hz

theorem slope_cap : d.plane.cap (d.plane.gradient d.trace) 2 = d.plane.cap d.traceSlope 2 :=
  congrArg (eLpNorm · 2 _) (funext fun x =>
    d.slope_length ⟨left_mem_Icc.mpr d.face.time.1.le,mem_univ x⟩)

theorem slope_ray : d.plane.S (d.plane.gradient d.trace) = d.plane.S d.traceSlope :=
  congrArg (eLpNorm · 2 _) (funext fun x => iSup_congr fun _ => iSup_congr fun ht =>
    congrArg _ (d.slope_length ⟨ht,mem_univ x⟩))

theorem divergence_length {z : Base} (hz : z ∈ strip d.s) :
    d.plane.length (d.plane.div d.torsion) z ≤
      d.plane.length d.massField z + d.flux z + 6 * d.square z :=
  d.C.divergence_le d.v d.face.time z hz

theorem curl_length {z : Base} (hz : z ∈ strip d.s) :
    d.plane.length (d.plane.ext d.torsion) z ≤ 4 * d.flux z + 16 * d.square z :=
  d.C.curl_le d.v d.face.time z hz

theorem codazzi_length {z : Base} (hz : z ∈ strip d.s) :
    d.plane.length (d.plane.div d.free) z ≤
      d.plane.length d.traceSlope z + 2 * d.flux z + 8 * d.square z :=
  d.C.codazzi_le d.v d.face.time z hz

theorem free_traceFree : d.plane.TraceFree d.free := d.C.traceFree d.v d.face.time

theorem free_length {z : Base} (hz : z ∈ strip d.s) :
    d.plane.length d.free z ≤ 8 * d.plane.length d.shear z :=
  d.C.shearFree_le d.v d.face.time hz

theorem square_nonneg (z : Base) : 0 ≤ d.square z := sq_nonneg _
theorem flux_nonneg (z : Base) : 0 ≤ d.flux z := d.C.curvatureSize_nonneg d.v d.face.time z

theorem finite : d.plane.E d.shear + d.plane.E d.torsion < ⊤ :=
  (le_add_right (le_add_right le_rfl)).trans_lt (d.face.energies.trans_lt ENNReal.ofReal_lt_top)

theorem slopes_finite : d.slopes < ⊤ := by
  refine lt_of_le_of_lt (add_le_add ?_ ?_) d.finite <;> rw [PlaneEnergy.E_eq] <;>
    exact le_add_right (le_add_right (le_add_right (le_add_left le_rfl)))

theorem shear_finite : d.plane.bulk d.shear 2 < ⊤ :=
  (ENNReal.add_lt_top.mp d.finite).1.trans_le' (by
    rw [PlaneEnergy.E_eq]
    exact le_add_right (le_add_right (le_add_right (le_add_right le_rfl))))

theorem torsion_finite : d.plane.bulk d.torsion 2 < ⊤ :=
  (ENNReal.add_lt_top.mp d.finite).2.trans_le' (by
    rw [PlaneEnergy.E_eq]
    exact le_add_right (le_add_right (le_add_right (le_add_right le_rfl))))

end Datum

/-- The curvature term of the Hodge estimate. -/
theorem Dominated.root {ι : Type*} {f g w : ι → ℝ≥0∞} (hf : f ≲ w) (hg : (fun i => g i ^ 2) ≲ w) :
    (fun i => f i ^ (1/2:ℝ) * g i) ≲ w := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨(C*D) ^ (1/2:ℝ),fun i => ?_⟩
  have h : g i = (g i ^ 2) ^ (1/2:ℝ) := by
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  have hw : (w i * w i) ^ (1/2:ℝ) = w i := by
    rw [← sq,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  calc
    f i ^ (1/2:ℝ) * g i = (f i * g i ^ 2) ^ (1/2:ℝ) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),← h]
    _ ≤ (C * w i * (D * w i)) ^ (1/2:ℝ) :=
      ENNReal.rpow_le_rpow (mul_le_mul' (hC i) (hD i)) (by norm_num)
    _ = _ := by
      rw [mul_mul_mul_comm,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),hw,
        ENNReal.coe_rpow_of_nonneg _ (by norm_num),ENNReal.coe_mul]

section Bounds

variable {K Λ : ℝ}

local notation "𝓗" => Datum.plane (K := K) (Λ := Λ)
local notation "𝓮" => Datum.source (K := K) (Λ := Λ)
local notation "𝔀" => Datum.total (K := K) (Λ := Λ)
local notation "𝓿" => Datum.absorbed (K := K) (Λ := Λ)

theorem source_absorbed : 𝓮 ≲ 𝓿 := .of_le fun _ => le_add_right le_rfl

theorem absorbed_total : 𝓿 ≲ 𝔀 := .of_le fun d => add_le_add le_rfl
  ((mul_le_mul_left d.small_le _).trans_eq (one_mul _))

theorem source_total : 𝓮 ≲ 𝔀 := .of_le fun _ => le_add_right le_rfl

theorem small_total : (fun d : Datum K Λ => d.small * d.total) ≲ 𝓿 := .of_le fun d => by
  rw [Datum.total,mul_add]
  exact add_le_add ((mul_le_mul_left d.small_le _).trans_eq (one_mul _)) le_rfl

/-- Transport with the small factor in every term. -/
theorem small_transport {r : ℕ} {F : Datum K Λ → SlabField 0 r} (hF : ∀ d, Smooth d.s (F d))
    {g : Datum K Λ → Base → ℝ} (hg : Controlled 𝓗 𝔀 g) (hg₀ : ∀ d z, 0 ≤ g d z) {A : ℝ}
    (hA : 0 ≤ A) (h : ∀ d : Datum K Λ, ∀ z ∈ strip d.s, d.plane.length (d.plane.DL (F d)) z ≤
      A * (d.ray z * d.plane.length (F d) z) + d.ray z * g d z)
    (hc : (fun d : Datum K Λ => d.plane.cap (F d) 2) ≲ 𝓮) :
    (fun d : Datum K Λ => d.plane.S (F d)) ≲ 𝓿 :=
  ray_transport 𝓗 hF Datum.ray_continuous Datum.ray_nonneg Datum.ray_unit hA
    (fun d => (d.ray_continuous).mul (hg.continuous d))
      (fun d z => mul_nonneg (d.ray_nonneg z) (hg₀ d z)) h (hc.trans source_absorbed)
        ((hg.ray_integrated Datum.ray_continuous Datum.ray_small).trans small_total)

variable (hK : 1 ≤ K) (hΛ : 1 ≤ Λ)

include hK hΛ

/-- The derivative `∇_B^P χ̂` in terms of X. -/
theorem incoming_total : (fun d : Datum K Λ => d.plane.bulk d.incoming 2) ≲ 𝔀 := by
  have h₁ := Controlled.length (H := 𝓗) (w := 𝔀) (fun d => d.plane.gradient_smooth d.torsion_smooth)
    (.of_le fun _ => le_add_left (le_add_left le_rfl))
  exact ((h₁.scale 16).add (((square_controlled hK hΛ).weaken source_total).scale 56)).bulk
    fun d z hz => d.C.incoming_le d.v d.face.time z hz

/-- The estimate of `d_Pτ`. -/
theorem traceSlope_absorbed :
    (fun d : Datum K Λ => d.plane.S (d.plane.gradient d.trace)) ≲ 𝓿 := by
  have h₁ := Controlled.length (H := 𝓗) (w := 𝔀) (fun d => d.plane.gradient_smooth d.shear_smooth)
    (.of_le fun _ => le_add_left (le_add_right le_rfl))
  have h₂ := Controlled.length (H := 𝓗) (w := 𝔀)
    (fun d => d.plane.gradient_smooth (d.field_smooth 2))
      (.le_of (fun _ => le_add_right (le_add_right (le_add_right (le_add_left le_rfl))))
        ((field_energy hK hΛ 2).trans source_total))
  refine small_transport (fun d => d.plane.gradient_smooth d.trace_smooth)
    (((h₁.add h₂).add ((square_controlled hK hΛ).weaken source_total)).scale 40)
      (fun d z => ?_) (by norm_num : (0:ℝ) ≤ 6) (fun d z hz =>
        (d.C.slope_le d.v d.face.time z hz).trans_eq ?_) (.le_of (fun d => ?_) caps_source)
  · exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (d.plane.zero_le_length _ z)
      (d.plane.zero_le_length _ z)) (d.square_nonneg z))
  · exact congrArg _ (mul_left_comm _ _ _)
  · rw [Datum.slope_cap]
    exact le_add_right (le_add_right (le_add_left le_rfl))

theorem slope_ray_absorbed : (fun d : Datum K Λ => d.plane.S d.traceSlope) ≲ 𝓿 :=
  .le_of (fun d => d.slope_ray.ge) (traceSlope_absorbed hK hΛ)

theorem slope_controlled : Controlled 𝓗 𝓿 fun d => d.plane.length d.traceSlope :=
  .length Datum.traceSlope_smooth
    (bulk_of_ray 𝓗 Datum.traceSlope_smooth (slope_ray_absorbed hK hΛ))

/-- The estimate of the mass function. -/
theorem mass_absorbed : (fun d : Datum K Λ => d.plane.S d.massField) ≲ 𝓿 := by
  have h₁ := (slope_controlled hK hΛ).weaken absorbed_total
  have h₂ := Controlled.length (H := 𝓗) Datum.incoming_smooth (incoming_total hK hΛ)
  refine small_transport Datum.mass_smooth
    ((((h₁.add h₂).add (flux_controlled.weaken source_total)).add
      ((square_controlled hK hΛ).weaken source_total)).scale 72) (fun d z => ?_)
        (by norm_num : (0:ℝ) ≤ 2) (fun d z hz =>
          (d.C.mass_le d.v d.face.time z hz).trans_eq ?_) (.le_of (fun d => ?_) caps_source)
  · exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg
      (d.plane.zero_le_length _ z) (d.plane.zero_le_length _ z)) (d.flux_nonneg z))
        (d.square_nonneg z))
  · exact congrArg _ (mul_left_comm _ _ _)
  · exact le_add_right (le_add_left le_rfl)

omit hK hΛ in
/-- The two terms of a Hodge estimate that contain the section curvature. -/
theorem curvature_term {r : ℕ} {F : Datum K Λ → SlabField 0 r}
    (hG : (fun d : Datum K Λ => eLpNorm d.plane.gauss 2 d.plane.ν) ≲ 𝓮)
    (hF : (fun d : Datum K Λ => d.plane.bulk (F d) 4 ^ 2) ≲ 𝓮) :
    (fun d : Datum K Λ => eLpNorm d.plane.gauss 2 d.plane.ν ^ (1/2:ℝ) * d.plane.bulk (F d) 4) ≲ 𝓿 :=
  (hG.root hF).trans source_absorbed

theorem gauss_source : (fun d : Datum K Λ => eLpNorm d.plane.gauss 2 d.plane.ν) ≲ 𝓮 :=
  .le_of (fun d => d.plane.norm_mono (fun z hz =>
    (d.C.gauss_le d.v d.face.time z hz).trans (le_abs_self _)) 2)
      (flux_controlled.add ((square_controlled hK hΛ).scale 18)).bound

theorem divergence_absorbed :
    (fun d : Datum K Λ => d.plane.bulk (d.plane.div d.torsion) 2) ≲ 𝓿 := by
  have hm := Controlled.length (H := 𝓗) Datum.mass_smooth
    (bulk_of_ray 𝓗 Datum.mass_smooth (mass_absorbed hK hΛ))
  have h := (hm.add (flux_controlled.weaken source_absorbed)).add
    (((square_controlled hK hΛ).weaken source_absorbed).scale 6)
  exact h.bulk fun d _ hz => d.divergence_length hz

theorem curl_absorbed :
    (fun d : Datum K Λ => d.plane.bulk (d.plane.ext d.torsion) 2) ≲ 𝓿 := by
  have h := ((flux_controlled.weaken source_absorbed).scale 4).add
    (((square_controlled hK hΛ).weaken source_absorbed).scale 16)
  exact h.bulk fun d _ hz => d.curl_length hz

theorem codazzi_absorbed :
    (fun d : Datum K Λ => d.plane.bulk (d.plane.div d.free) 2) ≲ 𝓿 := by
  have h := ((slope_controlled hK hΛ).add ((flux_controlled.weaken source_absorbed).scale 2)).add
    (((square_controlled hK hΛ).weaken source_absorbed).scale 8)
  exact h.bulk fun d _ hz => d.codazzi_length hz

/-- The Hodge estimate for ζ. -/
theorem torsion_absorbed :
    (fun d : Datum K Λ => d.plane.bulk (d.plane.gradient d.torsion) 2) ≲ 𝓿 := by
  obtain ⟨A,-,hA⟩ := PlaneEnergy.face_hodge
  have h := curvature_term (gauss_source hK hΛ)
    (fourth_of_ray Datum.torsion_smooth Datum.Q_torsion torsion_ray)
  have h₀ (d : Datum K Λ) := (hA d.plane).1 d.torsion_smooth d.torsion_finite
  exact Dominated.trans (.of_real A h₀)
    (((divergence_absorbed hK hΛ).add (curl_absorbed hK hΛ)).add h)

omit hK hΛ in
theorem free_bulk (d : Datum K Λ) (p : ℝ≥0∞) :
    d.plane.bulk d.free p ≤ ENNReal.ofReal 8 * d.plane.bulk d.shear p := by
  refine (d.plane.norm_mono (g := fun z => 8 * d.plane.length d.shear z) (fun z hz => ?_) p).trans
    ((eLpNorm_const_smul_le (c := (8:ℝ)) (f := d.plane.length d.shear)).trans_eq
      (by rw [Real.enorm_eq_ofReal_abs,abs_of_pos (by norm_num : (0:ℝ) < 8)]; rfl))
  rw [abs_of_nonneg (d.plane.zero_le_length _ z)]
  exact (d.free_length hz).trans (le_abs_self _)

/-- The Hodge estimate for `χ̂`. -/
theorem free_absorbed :
    (fun d : Datum K Λ => d.plane.bulk (d.plane.gradient d.free) 2) ≲ 𝓿 := by
  obtain ⟨A,-,hA⟩ := PlaneEnergy.face_hodge
  have h : (fun d : Datum K Λ => d.plane.bulk d.free 4 ^ 2) ≲ 𝓮 := by
    refine Dominated.trans (.of_real (8^2) fun d => ?_)
      (fourth_of_ray Datum.shear_smooth Datum.Q_shear shear_ray)
    rw [ENNReal.ofReal_pow (by norm_num),← mul_pow]
    exact pow_le_pow_left' (free_bulk d 4) 2
  have h₀ (d : Datum K Λ) := (hA d.plane).2 d.free_smooth d.free_traceFree
    ((free_bulk d 2).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top d.shear_finite))
  exact Dominated.trans (.of_real A h₀)
    ((codazzi_absorbed hK hΛ).add (curvature_term (gauss_source hK hΛ) h))

/-- The inequality `X ≲ η+hX`. -/
theorem slopes_absorbed : (fun d : Datum K Λ => d.slopes) ≲ 𝓿 := by
  have h := Controlled.length (H := 𝓗) (fun d => d.plane.gradient_smooth d.free_smooth)
    (free_absorbed hK hΛ)
  exact (((h.scale 8).add ((slope_controlled hK hΛ).scale 4)).bulk
    fun d z hz => d.C.gradient_shear_le d.v d.face.time z hz).add (torsion_absorbed hK hΛ)

/-- For small h, everything bounded by `η+X` is bounded by η. -/
theorem threshold : ∃ c : ℝ, 0 < c ∧ ∃ A : ℝ≥0, ∀ d : Datum K Λ, d.h ≤ c →
    d.total ≤ A * d.source := by
  obtain ⟨A,hA⟩ := slopes_absorbed hK hΛ
  refine ⟨(2*(A+1))⁻¹,by positivity,1 + 2*A,fun d hd => ?_⟩
  have hs : (A : ℝ≥0∞) * d.small ≤ 2⁻¹ := by
    have h : (A : ℝ) * d.h ≤ 2⁻¹ := by
      refine (mul_le_mul_of_nonneg_left hd A.coe_nonneg).trans ?_
      rw [mul_inv,mul_comm (2:ℝ)⁻¹,← mul_assoc]
      exact mul_le_of_le_one_left (by norm_num)
        (div_le_one_of_le₀ (by linarith only : (A:ℝ) ≤ A+1) (by positivity))
    rw [Datum.small,← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul A.coe_nonneg]
    exact (ENNReal.ofReal_le_ofReal h).trans_eq (by
      rw [ENNReal.ofReal_inv_of_pos zero_lt_two,ENNReal.ofReal_ofNat])
  have h : d.slopes ≤ A * d.source + 2⁻¹ * d.slopes := by
    refine (hA d).trans ?_
    rw [Datum.absorbed,mul_add,← mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_left hs _)
  have h₂ : d.slopes ≤ 2 * (A * d.source) := by
    have hb : (2:ℝ≥0∞)⁻¹ * d.slopes ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) d.slopes_finite.ne
    have hd : d.slopes = 2⁻¹ * d.slopes + 2⁻¹ * d.slopes := by
      rw [← add_mul,ENNReal.inv_two_add_inv_two,one_mul]
    have h₃ : (2:ℝ≥0∞)⁻¹ * d.slopes ≤ A * d.source :=
      (ENNReal.add_le_add_iff_right hb).mp (hd.symm.trans_le h)
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h₃ 2)
    rw [← mul_assoc,ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,one_mul]
  refine (add_le_add le_rfl h₂).trans_eq ?_
  push_cast
  ring

end Bounds

end Curvature.Optical.FixedFace
