import Curvature.Optical.FixedFace.EnergyProjections
import Curvature.Optical.FixedFace.Ordinary.Families
import Curvature.Optical.FixedFace.Ordinary.Mass

/-!
# The first step of the ordinary face energy

For `st:first-optical:fixed-ordinary:energy`. All data with fixed K and Λ form one family. The
Riccati and torsion rows on the rays give the time suprema of χ and ζ, the bulk norms of their
transported derivatives and the bulk norm of the square of all zero order fields, all `≲ η`.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section

namespace Curvature.Optical.FixedFace

open Bel (ChartPoint)
open Planar (Base strip)
open PlaneEnergy (rayNorm rayNorm_add rayNorm_length)
open Sharp.Frame (SlabField Smooth)

/-- Ordinary face data for fixed constants K and Λ. -/
structure Datum (K Λ : ℝ) where
  (S η v s h : ℝ)
  B : Lapse.Data S Λ η
  C : Charts B K
  face : OrdinaryFace C v s h

namespace Datum

variable {K Λ : ℝ} (d : Datum K Λ)

/-- The plane energy of the face. -/
def plane : PlaneEnergy K d.s := d.C.plane d.v d.face.time

/-- The size η. -/
def source : ℝ≥0∞ := ENNReal.ofReal d.η

/-- The size h. -/
def small : ℝ≥0∞ := ENNReal.ofReal d.h

def shear : SlabField 0 2 := d.C.shear d.v
def torsion : SlabField 0 1 := d.C.torsion d.v
def trace : SlabField 0 0 := d.C.onFace d.v d.C.tau
def field (i : Fin 5) : SlabField 0 (Charts.rank i) := d.C.energyField d.v i

/-- The sum of the sizes of the fields with small ray norm. -/
def ray (z : Base) : ℝ := d.C.raySize d.v d.face.time z

/-- The square of the size of all zero order fields. -/
def square (z : Base) : ℝ := d.C.totalSize d.v d.face.time z ^ 2

/-- The size of the five curvature fields. -/
def flux (z : Base) : ℝ := d.C.curvatureSize d.v d.face.time z

theorem shear_smooth : Smooth d.s d.shear := d.C.shear_smooth d.v d.face.time
theorem torsion_smooth : Smooth d.s d.torsion := d.C.torsion_smooth d.v d.face.time
theorem trace_smooth : Smooth d.s d.trace := d.C.onFace_smooth d.v d.face.time d.C.tau_smooth
theorem field_smooth (i : Fin 5) : Smooth d.s (d.field i) :=
  d.C.energyField_smooth d.v d.face.time i

theorem ray_continuous : ContinuousOn d.ray (strip d.s) := d.C.raySize_continuous d.v d.face.time
theorem ray_nonneg (z : Base) : 0 ≤ d.ray z := d.C.raySize_nonneg d.v d.face.time z

theorem small_le : d.small ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (d.face.small.2.trans (by norm_num))

/-- The common ray norm is at most h. -/
theorem ray_small : rayNorm d.s d.ray ≤ d.small := by
  have c₁ := d.plane.length_continuous d.shear_smooth
  have c₂ := d.plane.length_continuous (d.field_smooth 2)
  have c₃ := d.plane.length_continuous (d.field_smooth 1)
  have c₄ := d.plane.length_continuous d.torsion_smooth
  refine ((rayNorm_add ((c₁.add c₂).add c₃) c₄).trans (add_le_add
    ((rayNorm_add (c₁.add c₂) c₃).trans (add_le_add (rayNorm_add c₁ c₂) le_rfl))
      le_rfl)).trans d.face.rays

theorem ray_unit : rayNorm d.s d.ray ≤ 1 := d.ray_small.trans d.small_le

theorem Q_shear : d.plane.Q d.shear ≤ 1 :=
  (d.face.ray).trans d.small_le

theorem Q_torsion : d.plane.Q d.torsion ≤ 1 :=
  (le_add_left le_rfl).trans (d.face.rays.trans d.small_le)

end Datum

section Bounds

variable {K Λ : ℝ}

local notation "𝓗" => Datum.plane (K := K) (Λ := Λ)
local notation "𝓮" => Datum.source (K := K) (Λ := Λ)

theorem of_source {c : ℝ} {f : Datum K Λ → ℝ≥0∞}
    (h : ∀ d, f d ≤ ENNReal.ofReal (c * d.η)) : f ≲ 𝓮 :=
  .of_real |c| fun d => (h d).trans ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (le_abs_self c) d.B.range.1)).trans_eq (ENNReal.ofReal_mul (abs_nonneg c)))

theorem flux_controlled : Controlled 𝓗 𝓮 Datum.flux := by
  refine ⟨fun d => d.C.curvatureSize_continuous d.v d.face.time,.of_le fun d => ?_⟩
  have he : d.flux = ∑ i, fun z => d.C.curvatureSizes d.v d.face.time z i :=
    funext fun z => by rw [Finset.sum_apply]; rfl
  have h := eLpNorm_sum_le (s := Finset.univ) (μ := d.plane.ν) (p := 2)
    (f := fun i z => d.C.curvatureSizes d.v d.face.time z i) (fun i _ => d.plane.measured_bulk
      (d.C.curvatureSizes_continuous d.v d.face.time i)) one_le_two
  rw [he]
  exact h.trans d.face.curvature

/-- The caps of the datum. -/
theorem caps_source : (fun d : Datum K Λ => d.plane.cap d.shear 2 + d.plane.cap d.shear 4 +
    d.plane.cap d.torsion 2 + d.plane.cap d.torsion 4 +
      d.plane.cap (d.C.sectionGradient d.v d.C.tau) 2 + d.plane.cap (d.C.onFace d.v d.C.mass) 2 +
        d.plane.cap (d.C.onFace d.v d.C.incomingLapse) 2) ≲ 𝓮 :=
  of_source fun d => d.face.caps

/-- The ray estimate for χ. -/
theorem shear_ray : (fun d : Datum K Λ => d.plane.S d.shear) ≲ 𝓮 := by
  refine ray_transport 𝓗 (F := Datum.shear) (q := Datum.ray) (A := 12)
    (f := fun d z => 4 * d.flux z) Datum.shear_smooth Datum.ray_continuous Datum.ray_nonneg
      Datum.ray_unit (by norm_num) (flux_controlled.scale 4).continuous
        (fun d z => mul_nonneg (by norm_num) (d.C.curvatureSize_nonneg d.v d.face.time z))
          (fun d z hz => d.C.riccati_le d.v d.face.time z hz)
            (.le_of (fun d => ?_) caps_source) (flux_controlled.scale 4).integrated
  exact le_add_right (le_add_right (le_add_right (le_add_right (le_add_right
    (le_add_right le_rfl)))))

/-- The product of the ray size with `|χ|`. -/
theorem shear_product : Controlled 𝓗 𝓮 fun d z => d.ray z * d.plane.length d.shear z :=
  ray_controlled 𝓗 Datum.shear_smooth Datum.ray_continuous Datum.ray_unit shear_ray

theorem shear_transport : (fun d : Datum K Λ => d.plane.bulk (d.plane.DL d.shear) 2) ≲ 𝓮 :=
  ((shear_product.scale 12).add (flux_controlled.scale 4)).bulk
    fun d z hz => d.C.riccati_le d.v d.face.time z hz

theorem torsion_transport : (fun d : Datum K Λ => d.plane.bulk (d.plane.DL d.torsion) 2) ≲ 𝓮 :=
  ((shear_product.scale 8).add (flux_controlled.scale 2)).bulk
    fun d z hz => d.C.torsion_le d.v d.face.time z hz

theorem trace_transport : (fun d : Datum K Λ => d.plane.bulk (d.plane.DL d.trace) 2) ≲ 𝓮 :=
  (shear_product.scale 20).bulk fun d z hz => d.C.trace_le d.v d.face.time z hz

/-- The ray estimate for ζ, with coefficient zero. -/
theorem torsion_ray : (fun d : Datum K Λ => d.plane.S d.torsion) ≲ 𝓮 := by
  have hL := Controlled.length (H := 𝓗) (fun d => d.plane.DL_smooth d.torsion_smooth)
    torsion_transport
  refine ray_transport 𝓗 (F := Datum.torsion) (q := Datum.ray) (A := 0)
    Datum.torsion_smooth Datum.ray_continuous Datum.ray_nonneg Datum.ray_unit le_rfl
      hL.continuous (fun d z => d.plane.zero_le_length _ z) (fun d z hz => ?_)
        (.le_of (fun d => ?_) caps_source) hL.integrated
  · rw [zero_mul,zero_add]
  · exact le_add_right (le_add_right (le_add_right (le_add_right (le_add_left le_rfl))))

/-- The fourth powers of χ and ζ. -/
theorem fourth_of_ray {r : ℕ} {F : Datum K Λ → SlabField 0 r} (hF : ∀ d, Smooth d.s (F d))
    (hQ : ∀ d : Datum K Λ, d.plane.Q (F d) ≤ 1)
    (h : (fun d : Datum K Λ => d.plane.S (F d)) ≲ 𝓮) :
    (fun d : Datum K Λ => d.plane.bulk (F d) 4 ^ 2) ≲ 𝓮 :=
  Dominated.trans (.of_real (√K) fun d => (d.plane.four_sq (hF d)).trans
    (mul_le_mul_right ((mul_le_mul_left (hQ d) _).trans_eq (one_mul _)) _)) h

theorem source_le (d : Datum K Λ) : d.source ≤ 1 :=
  ENNReal.ofReal_le_one.mpr d.B.range.2

section Fields

variable (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) (i : Fin 5)

include hK hΛ

/-- The energies and suprema of the five fields κ, κ̄, d, ν, `k_P` with the signed flux. -/
theorem field_source : (fun d : Datum K Λ => d.plane.E (d.field i) + d.plane.S (d.field i) +
    (d.plane.mixed (d.field i) 4 + d.plane.bulk (d.field i) 4)) ≲ 𝓮 := by
  obtain ⟨c,-,h⟩ := field_norms K Λ hK hΛ
  exact of_source fun d =>
    h d.S d.η d.B d.C d.v d.s d.h d.face.toFace (Or.inr d.face.curvature) i

theorem field_energy : (fun d : Datum K Λ => d.plane.E (d.field i)) ≲ 𝓮 :=
  .le_of (fun _ => le_add_right (le_add_right le_rfl)) (field_source hK hΛ i)

theorem field_ray : (fun d : Datum K Λ => d.plane.S (d.field i)) ≲ 𝓮 :=
  .le_of (fun _ => le_add_right (le_add_left le_rfl)) (field_source hK hΛ i)

theorem field_fourth : (fun d : Datum K Λ => d.plane.bulk (d.field i) 4 ^ 2) ≲ 𝓮 := by
  have h : (fun d : Datum K Λ => d.plane.bulk (d.field i) 4) ≲ 𝓮 :=
    .le_of (fun _ => le_add_left (le_add_left le_rfl)) (field_source hK hΛ i)
  simp only [sq]
  exact (h.mul h).trans (.drop source_le)

omit i in
/-- Every product of two zero order fields costs η in the bulk. -/
theorem square_controlled : Controlled 𝓗 𝓮 Datum.square := by
  have hχ := Controlled.of_fourth (H := 𝓗) Datum.shear_smooth
    (fourth_of_ray Datum.shear_smooth Datum.Q_shear shear_ray)
  have hζ := Controlled.of_fourth (H := 𝓗) Datum.torsion_smooth
    (fourth_of_ray Datum.torsion_smooth Datum.Q_torsion torsion_ray)
  have hF := Controlled.sum (H := 𝓗) Finset.univ fun i _ =>
    Controlled.of_fourth (H := 𝓗) (fun d => d.field_smooth i) (field_fourth hK hΛ i)
  refine .of_le (fun d => (d.C.totalSize_continuous d.v d.face.time).pow 2) (fun d z _ => ?_)
    (((hχ.add hζ).scale 4).add (hF.scale 10))
  have h₁ := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun i => d.plane.length (d.field i) z)
  have h₂ : d.square z = (d.plane.length d.shear z + d.plane.length d.torsion z +
      ∑ i, d.plane.length (d.field i) z) ^ 2 := rfl
  have h₃ : ((Finset.univ : Finset (Fin 5)).card : ℝ) = 5 := by norm_num
  have h₀ : 0 ≤ d.square z := sq_nonneg _
  rw [abs_of_nonneg h₀,h₂]
  rw [h₃] at h₁
  nlinarith only [h₁,sq_nonneg (d.plane.length d.shear z - d.plane.length d.torsion z),
    sq_nonneg (d.plane.length d.shear z + d.plane.length d.torsion z -
      ∑ i, d.plane.length (d.field i) z)]

end Fields

end Bounds

end Curvature.Optical.FixedFace
