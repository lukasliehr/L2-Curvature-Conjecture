import Curvature.Optical.FixedFace.Ordinary.Remaining

/-!
# The single terms of the ordinary face energy

For `st:first-optical:fixed-ordinary:energy`. Every term of the statement is bounded by `η+X`, with
X the sum of the bulk norms of `∇χ` and `∇ζ`, uniformly in the family of all ordinary face data
for fixed K and Λ. The terms with b need no absorption.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section

namespace Curvature.Optical.FixedFace

open Bel (ChartPoint)
open NormalizedPhase.Interval
open Planar (Base strip)
open Sharp.Frame (SlabField Smooth)

section Bounds

variable {K Λ : ℝ}

local notation "𝓗" => Datum.plane (K := K) (Λ := Λ)
local notation "𝓮" => Datum.source (K := K) (Λ := Λ)
local notation "𝔀" => Datum.total (K := K) (Λ := Λ)

variable (hK : 1 ≤ K) (hΛ : 1 ≤ Λ)

include hK hΛ

/-- The estimate of `Lb`. -/
theorem lapse_ray : (fun d : Datum K Λ => d.plane.S (d.plane.DL d.lapse)) ≲ 𝓮 :=
  ray_scale 𝓗 (fun d => d.field_smooth 2) (Real.sqrt_nonneg K)
    (fun d z hz => d.C.lapse_le d.v d.face.time z hz) (field_ray hK hΛ 2)

/-- The estimate of `d_Pb`. -/
theorem lapseSlope_ray : (fun d : Datum K Λ => d.plane.S d.lapseSlope) ≲ 𝓮 :=
  ray_add 𝓗 Datum.torsion_smooth (fun d => d.field_smooth 0)
    (mul_nonneg zero_le_two (Real.sqrt_nonneg K))
      (fun d z hz => d.C.lapse_slope_le d.v d.face.time z hz) torsion_ray (field_ray hK hΛ 0)

/-- The estimate of `Bτ`. -/
theorem incomingTrace_ray : (fun d : Datum K Λ => d.plane.S d.incomingTrace) ≲ 𝔀 :=
  ray_add 𝓗 Datum.mass_smooth (fun d => d.field_smooth 3) (A := 1+(1+K))
    (by linarith only [hK]) (fun d _ hz =>
      d.C.incomingTrace_le d.v d.face.time hz (d.trace_bound hK hz))
        ((mass_absorbed hK hΛ).trans absorbed_total) ((field_ray hK hΛ 3).trans source_total)

theorem symbol_cap : (fun d : Datum K Λ => d.plane.cap d.symbol 2) ≲ 𝓮 :=
  cap_add 𝓗 Datum.incomingLapse_smooth (fun d => d.field_smooth 3) (A := 1+√K)
    (by positivity) (fun d _ hz => d.C.symbol_cap_le d.v d.face.time hz)
      (.le_of (fun _ => le_add_left le_rfl) caps_source)
        (.le_of (fun _ => le_add_right (le_add_left le_rfl)) (field_energy hK hΛ 3))

/-- The estimate of `B b-bν`, transported with coefficient zero. -/
theorem symbol_ray : (fun d : Datum K Λ => d.plane.S d.symbol) ≲ 𝓮 := by
  have hf := (flux_controlled.add ((square_controlled hK hΛ).scale 6)).scale (2*√K)
  refine ray_transport 𝓗 Datum.symbol_smooth Datum.ray_continuous Datum.ray_nonneg Datum.ray_unit
    le_rfl hf.continuous (fun d z => mul_nonneg (by positivity) (add_nonneg (d.flux_nonneg z)
      (mul_nonneg (by norm_num) (d.square_nonneg z)))) (fun d z hz => ?_)
        (symbol_cap hK hΛ) hf.integrated
  rw [zero_mul,zero_add]
  exact d.C.symbol_le d.v d.face.time z hz

/-- The estimate of `B b`. -/
theorem incomingLapse_ray : (fun d : Datum K Λ => d.plane.S d.incomingLapse) ≲ 𝓮 :=
  ray_add 𝓗 Datum.symbol_smooth (fun d => d.field_smooth 3) (A := 1+√K)
    (by positivity) (fun d _ hz => d.C.incomingLapse_le d.v d.face.time hz)
      (symbol_ray hK hΛ) (field_ray hK hΛ 3)

theorem quotientSlope_total : (fun d : Datum K Λ => d.plane.bulk d.quotientSlope 2) ≲ 𝔀 := by
  have h₁ := (slope_controlled hK hΛ).weaken absorbed_total
  have h₂ := Controlled.length (H := 𝓗) Datum.lapseSlope_smooth
    ((bulk_of_ray 𝓗 Datum.lapseSlope_smooth (lapseSlope_ray hK hΛ)).trans source_total)
  have h := (h₁.scale (2*√K)).add (h₂.scale (2 * (√K ^ 2 * (1+K))))
  exact h.bulk fun d _ hz => d.quotientSlope_length hK hz

theorem transportedQuotient_total :
    (fun d : Datum K Λ => d.plane.bulk (d.plane.DL d.quotient) 2) ≲ 𝔀 := by
  have h₁ := Controlled.length (H := 𝓗) (fun d => d.plane.DL_smooth d.trace_smooth)
    (trace_transport.trans source_total)
  have s₂ (d : Datum K Λ) := d.plane.DL_smooth d.lapse_smooth
  have h₂ := Controlled.length (H := 𝓗) s₂
    ((bulk_of_ray 𝓗 s₂ (lapse_ray hK hΛ)).trans source_total)
  have h := (h₁.scale √K).add (h₂.scale (√K ^ 2 * (1+K)))
  exact h.bulk fun d _ hz => d.transportedQuotient_length hK hz

theorem incomingQuotient_total : (fun d : Datum K Λ => d.plane.bulk d.incomingQuotient 2) ≲ 𝔀 := by
  have h₁ := Controlled.length (H := 𝓗) Datum.incomingTrace_smooth
    (bulk_of_ray 𝓗 Datum.incomingTrace_smooth (incomingTrace_ray hK hΛ))
  have h₂ := Controlled.length (H := 𝓗) Datum.incomingLapse_smooth
    ((bulk_of_ray 𝓗 Datum.incomingLapse_smooth (incomingLapse_ray hK hΛ)).trans source_total)
  have h := (h₁.scale √K).add (h₂.scale (√K ^ 2 * (1+K)))
  exact h.bulk fun d _ hz => d.incomingQuotient_length hK hz

omit hK hΛ in
/-- The energy of χ before the absorption. -/
theorem shear_energy : (fun d : Datum K Λ => d.plane.E d.shear) ≲ 𝔀 := by
  refine ((((bulk_of_ray 𝓗 Datum.shear_smooth shear_ray).trans source_total).add ?_).add
    (shear_transport.trans source_total)).add ?_ |>.add ?_
  · exact .of_le fun _ => le_add_left (le_add_right le_rfl)
  · exact (Dominated.le_of (fun _ => le_add_right (le_add_right (le_add_right (le_add_right
      (le_add_right (le_add_right le_rfl)))))) caps_source).trans source_total
  · exact (Dominated.le_of (fun _ => le_add_right (le_add_right (le_add_right (le_add_right
      (le_add_right (le_add_left le_rfl)))))) caps_source).trans source_total

omit hK hΛ in
/-- The energy of ζ before the absorption. -/
theorem torsion_energy : (fun d : Datum K Λ => d.plane.E d.torsion) ≲ 𝔀 := by
  refine ((((bulk_of_ray 𝓗 Datum.torsion_smooth torsion_ray).trans source_total).add ?_).add
    (torsion_transport.trans source_total)).add ?_ |>.add ?_
  · exact .of_le fun _ => le_add_left (le_add_left le_rfl)
  · exact (Dominated.le_of (fun _ => le_add_right (le_add_right (le_add_right (le_add_right
      (le_add_left le_rfl))))) caps_source).trans source_total
  · exact (Dominated.le_of (fun _ => le_add_right (le_add_right (le_add_right
      (le_add_left le_rfl)))) caps_source).trans source_total

end Bounds

end Curvature.Optical.FixedFace
