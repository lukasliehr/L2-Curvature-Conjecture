import Curvature.Optical.FixedFace.Ordinary.Restrict
import Curvature.Optical.FixedFace.Ordinary.Terms

/-!
# The ordinary optical energy on a fixed face

`st:first-optical:fixed-ordinary:energy`. For ordinary face data with small h all energies, time
suprema and transverse derivatives of the statement are at most `Cη`, with c and C chosen from K
and Λ before the datum. The estimate holds for both bulk measures and on every shorter face.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section

namespace Curvature.Optical

namespace PlaneEnergy

open Planar (Base)
open Sharp.Frame (SlabField)

variable {K s : ℝ} (H : PlaneEnergy K s)

/-- The change of the bulk measure. -/
theorem measure_two (f : Base → ℝ) :
    eLpNorm f 2 H.μ ≤ 2 * eLpNorm f 2 H.ν := by
  refine (eLpNorm_mono_measure f H.μ_le).trans ?_
  rw [eLpNorm_smul_measure_of_ne_zero two_ne_zero,smul_eq_mul]
  refine mul_le_mul_left ?_ _
  exact (ENNReal.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (ENNReal.rpow_one 2)

theorem energy_two {r : ℕ} (F : SlabField 0 r) :
    H.energy H.μ F ≤ 2 * H.energy H.ν F := by
  have h (x : ℝ≥0∞) : x ≤ 2 * x := by
    rw [two_mul]
    exact le_add_left le_rfl
  simp only [energy,mul_add]
  exact add_le_add (add_le_add (add_le_add (add_le_add (H.measure_two _) (H.measure_two _))
    (H.measure_two _)) (h _)) (h _)

/-- The energies E and `E₀` of the two bulk measures. -/
theorem energy_measures {r : ℕ} (F : SlabField 0 r) :
    H.energy H.ν F = H.E F ∧ H.energy H.μ F = H.E₀ F := ⟨rfl,rfl⟩

end PlaneEnergy

namespace FixedFace

open Bel (ChartPoint)
open NormalizedPhase.Interval
open Planar (Base strip)
open Sharp.Frame (SlabField Smooth)

/-- The left side of the estimate on the face over `[0,s]` for the bulk measure m. The rows are the
energies of χ and ζ, the bulk norm of `∇_B^P χ̂`, the time suprema of χ, ζ, `d_Pτ`, μ, `Bτ`, `Lb`,
`B b` and `d_Pb`, and the bulk norms of `d_P(b⁻¹τ)`, `L(b⁻¹τ)` and `B(b⁻¹τ)`. -/
def Charts.ordinaryEnergy {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ}
    (hs : s ∈ Ioc 0 S) (m : Measure Base) : ℝ≥0∞ :=
  let H := C.plane v hs
  H.energy m (C.shear v) + H.energy m (C.torsion v) + eLpNorm (H.length (C.incomingField v)) 2 m +
    (H.S (C.shear v) + H.S (C.torsion v) + H.S (C.sectionGradient v C.tau) +
      H.S (C.onFace v C.mass) + H.S (C.onFace v C.incomingTrace) +
        H.S (H.DL (C.onFace v (b B C.U))) + H.S (C.onFace v C.incomingLapse) +
          H.S (C.sectionGradient v (b B C.U))) +
    (eLpNorm (H.length (C.sectionGradient v C.quotient)) 2 m +
      eLpNorm (H.length (H.DL (C.onFace v C.quotient))) 2 m +
        eLpNorm (H.length (C.onFace v fun p =>
          fderivWithin ℝ C.quotient (Lapse.slab S) p (Lbar B C.U p))) 2 m)

theorem Charts.ordinaryEnergy_two {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ)
    {s : ℝ} (hs : s ∈ Ioc 0 S) : C.ordinaryEnergy v hs (C.plane v hs).μ ≤
      2 * C.ordinaryEnergy v hs (C.plane v hs).ν := by
  have h (x : ℝ≥0∞) : x ≤ 2 * x := by
    rw [two_mul]
    exact le_add_left le_rfl
  have hm := (C.plane v hs).measure_two
  simp only [Charts.ordinaryEnergy]
  rw [mul_add,mul_add,mul_add,mul_add]
  refine add_le_add (add_le_add (add_le_add (add_le_add ((C.plane v hs).energy_two _)
    ((C.plane v hs).energy_two _)) (hm _)) (h _)) ?_
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add (hm _) (hm _)) (hm _)

/-- All terms before the absorption. -/
theorem ordinary_total (K Λ : ℝ) (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) :
    (fun d : Datum K Λ => d.C.ordinaryEnergy d.v d.face.time d.plane.ν) ≲
      Datum.total (K := K) (Λ := Λ) := by
  have h₁ := ((shear_energy (K := K) (Λ := Λ)).add torsion_energy).add (incoming_total hK hΛ)
  have h₂ := ((((((((shear_ray (K := K) (Λ := Λ)).trans source_total).add
    (torsion_ray.trans source_total)).add ((slope_ray_absorbed hK hΛ).trans absorbed_total)).add
      ((mass_absorbed hK hΛ).trans absorbed_total)).add (incomingTrace_ray hK hΛ)).add
        ((lapse_ray hK hΛ).trans source_total)).add
          ((incomingLapse_ray hK hΛ).trans source_total)).add
            ((lapseSlope_ray hK hΛ).trans source_total)
  have h₃ := ((quotientSlope_total hK hΛ).add (transportedQuotient_total hK hΛ)).add
    (incomingQuotient_total hK hΛ)
  exact (h₁.add h₂).add h₃

/-- `st:first-optical:fixed-ordinary:energy`. The constants depend on K and Λ only. The bound holds
for the measures `n dt dA_t` and `dt dA_t` and for the restriction to `[0,s']` for `0 < s' ≤ s`. -/
theorem ordinary_energy (K Λ : ℝ) (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) : ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
    ∀ {S η : ℝ} {B : Lapse.Data S Λ η} {C : Charts B K} {v s h : ℝ} (F : OrdinaryFace C v s h),
      h ≤ c → ∀ {s' : ℝ} (hs : s' ∈ Ioc 0 s),
        let H := C.plane v (prefix_time F.time hs)
        C.ordinaryEnergy v (prefix_time F.time hs) H.ν ≤ ENNReal.ofReal (A*η) ∧
          C.ordinaryEnergy v (prefix_time F.time hs) H.μ ≤ ENNReal.ofReal (A*η) := by
  obtain ⟨c,hc,A₁,h₁⟩ := threshold (K := K) (Λ := Λ) hK hΛ
  obtain ⟨A₂,h₂⟩ := ordinary_total K Λ hK hΛ
  refine ⟨c,2*(A₂*A₁+1),hc,by positivity,?_⟩
  intro S η B C v s h F hh s' hs H
  have hη := B.range.1
  let d : Datum K Λ := ⟨S,η,v,s',h,B,C,F.restrict hs⟩
  have h₃ : C.ordinaryEnergy v (prefix_time F.time hs) H.ν ≤ ENNReal.ofReal ((A₂*A₁+1)*η) := by
    refine (h₂ d).trans ((mul_le_mul_right (h₁ d hh) _).trans ?_)
    rw [← mul_assoc,ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.coe_mul,← ENNReal.ofReal_coe_nnreal,NNReal.coe_mul]
    exact ENNReal.ofReal_le_ofReal (by linarith only)
  have h₄ : 2 * ENNReal.ofReal ((A₂*A₁+1)*η) = ENNReal.ofReal (2*(A₂*A₁+1)*η) := by
    rw [mul_assoc,ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]
  constructor
  · refine h₃.trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith only [mul_nonneg (mul_nonneg A₂.coe_nonneg A₁.coe_nonneg) hη,hη]
  · exact (C.ordinaryEnergy_two v _).trans ((mul_le_mul_right h₃ 2).trans_eq h₄)

/-- The estimate under the smallness condition `h+√η ≤ c`. -/
theorem ordinary_energy_root (K Λ : ℝ) (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) : ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
    ∀ {S η : ℝ} {B : Lapse.Data S Λ η} {C : Charts B K} {v s h : ℝ} (F : OrdinaryFace C v s h),
      h + √η ≤ c → ∀ {s' : ℝ} (hs : s' ∈ Ioc 0 s),
        let H := C.plane v (prefix_time F.time hs)
        C.ordinaryEnergy v (prefix_time F.time hs) H.ν ≤ ENNReal.ofReal (A*η) ∧
          C.ordinaryEnergy v (prefix_time F.time hs) H.μ ≤ ENNReal.ofReal (A*η) := by
  obtain ⟨c,A,hc,hA,H⟩ := ordinary_energy K Λ hK hΛ
  exact ⟨c,A,hc,hA,fun F hh _ hs =>
    H F ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hh) hs⟩

end FixedFace

end Curvature.Optical
