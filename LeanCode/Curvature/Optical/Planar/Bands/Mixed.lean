import Curvature.Optical.Planar.Bands.Field

/-!
# The mixed norms of heat outputs

A field whose slices are inadmissible on a set of positive time
measure has infinite block norm. On the admissible domain the
comparison between the two inner measures is uniform in the outer
exponent, with no change in the case of the essential supremum.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Planar.Bands
open Sharp.Frame (Leaf Slab SlabField)
open Sharp.Frame.Slab (field)
open Sharp.Interface (dt)
open Heat.Parameter (Time completed Lists)
open Heat (Profiles)
open Sharp.HeatComparison (timeNorm timeNorm_eq mixedHeat)

variable {T K : ℝ} {a b : ℕ} (p : Profiles) (q : ℝ≥0∞) (A : Slab K T)
    {F G : SlabField a b}

theorem timeNorm_scale {f g : Time T → ℝ≥0∞} {c : ℝ≥0∞}
    (hg : Measurable[completed T,_] g) (h : ∀ t, f t ≤ c * g t) :
    timeNorm q f ≤ c * timeNorm q g := by
  let μ := (dt T).completion
  have hm : Measurable (α := NullMeasurableSpace (Time T) (dt T)) g := hg
  rw [timeNorm,timeNorm,← extended_norm_scale (μ := μ) hm.aemeasurable]
  exact eLpNorm_mono_enorm fun t => by simpa only [enorm_eq_self] using h t

theorem timeNorm_congr {f g : Time T → ℝ≥0∞} (he : f =ᵐ[dt T] g) :
    timeNorm q f = timeNorm q g :=
  eLpNorm_congr_ae ((measurePreserving_from_completion (dt T)).quasiMeasurePreserving.ae_eq_comp he)

open scoped Classical in
def Pq (F : SlabField a b) :=
  if Admissible A F then ∑' j, timeNorm q (fun t => dx p (A.leaves t) (sample A F t) j) else ⊤

open scoped Classical in
def Phq (F : SlabField a b) :=
  if Admissible A F then mixedHeat p q A.leaves (sample A F) else ⊤

abbrev P₂ (p : Profiles) (A : Slab K T) (F : SlabField a b) := Pq p 2 A F

theorem outside (h : ¬ Admissible A F) : Pq p q A F = ⊤ ∧ Phq p q A F = ⊤ :=
  ⟨if_neg h,if_neg h⟩

theorem Pq_eq (h : Admissible A F) :
    Pq p q A F = ∑' j, timeNorm q (fun t => dx p (A.leaves t) (sample A F t) j) :=
  if_pos h

theorem Phq_eq (h : Admissible A F) :
    Phq p q A F = mixedHeat p q A.leaves (sample A F) := if_pos h

theorem Pq_low_high (h : Admissible A F) :
    Pq p q A F =
      timeNorm q (fun t => ‖(A.leaves t).read (a+b)
        (Q p (A.leaves t) (a+b) (-1) (sample A F t))‖ₑ) +
      ∑' j : ℕ, timeNorm q (fun t => ‖(A.leaves t).read (a+b)
        (P p (A.leaves t) (a+b) j (sample A F t))‖ₑ) := by
  rw [Pq_eq p q A h,tsum_eq_zero_add' ENNReal.summable]
  rfl

theorem Pq_extend (hF : MeasurableField T F) (h : Admissible A F) :
    Pq p q A F = ∑' j, eLpNorm (extend (output p A F j)) q (Sharp.time T) := by
  rw [Pq_eq p q A h]
  refine tsum_congr fun j => ?_
  rw [timeNorm_eq (measurable_dx p A hF j),extend_norm]
  exact eLpNorm_enorm (output p A F j)

theorem mixed_comparison (hF : MeasurableField T F) (h : Admissible A F) :
    (ENNReal.ofReal (√K))⁻¹ * Pq p q A F ≤ Phq p q A F ∧
    Phq p q A F ≤ ENNReal.ofReal (√K) * Pq p q A F := by
  rw [Pq_eq p q A h,Phq_eq p q A h,mixedHeat]
  constructor
  · apply compare_left (A.P 0).pos
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun j =>
      timeNorm_scale q (measurable_output p A hF j).2 (fun t => dx_le p _ _ j)
  · rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun j =>
      timeNorm_scale q (measurable_dx p A hF j) (fun t => area_le p _ _ j)

theorem mixed_congr (he : field F =ᵐ[Sharp.Interface.measure T] field G) :
    Pq p q A F = Pq p q A G ∧ Phq p q A F = Phq p q A G := by
  by_cases h : Admissible A F
  · have h' := (admissible_congr A he).mp h
    rw [Pq_eq p q A h,Pq_eq p q A h',Phq_eq p q A h,Phq_eq p q A h',mixedHeat,mixedHeat]
    exact ⟨tsum_congr fun j => timeNorm_congr q ((sample_congr A he).mono fun t ht =>
      congrArg (fun x => dx p (A.leaves t) x j) ht),
      tsum_congr fun j => timeNorm_congr q ((sample_congr A he).mono fun t ht =>
        congrArg (fun x => Sharp.Bands.a (A.leaves t) p x j) ht)⟩
  have h' := mt (admissible_congr A he).mpr h
  exact ⟨(outside p q A h).1.trans (outside p q A h').1.symm,
    (outside p q A h).2.trans (outside p q A h').2.symm⟩

end Curvature.Optical.Planar.Bands
