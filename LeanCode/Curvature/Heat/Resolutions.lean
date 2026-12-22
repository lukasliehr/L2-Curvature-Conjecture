import Curvature.Heat.Resolutions.Leaf

/-!
# Measurable families of heat and spectral resolutions

Definition 22.24 (`st:heat-b:resolutions`). Choose the profile and
the planar cutoff before the family. The Hilbert spaces may vary with
time. Only the scalar norms of the blocks need to be Lebesgue measurable.
Extend these norms by zero off the time set and use restricted Lebesgue
measure, including at the infinite exponent.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Heat.Resolution

variable {T : Set ℝ} {L : T → Leaf}

abbrev LeafField (L : T → Leaf) := ∀ t : T, (L t).Carrier

open scoped Classical in
def size (f : LeafField L) (t : ℝ) : ℝ :=
  if ht : t ∈ T then ‖f ⟨t,ht⟩‖ else 0

theorem size_mem (f : LeafField L) {t : ℝ} (ht : t ∈ T) :
    size f t = ‖f ⟨t,ht⟩‖ := dif_pos ht

theorem size_nonneg (f : LeafField L) (t : ℝ) : 0 ≤ size f t := by
  unfold size
  split
  · exact norm_nonneg _
  · exact le_rfl

/-- Measurability in the completion of the restricted Lebesgue measure. -/
def MeasurableSize (f : LeafField L) : Prop :=
  NullMeasurable (size f) (volume.restrict T)

def mixed (p : ℝ≥0∞) (f : LeafField L) : ℝ≥0∞ :=
  eLpNorm (size f) p (volume.restrict T)

theorem mixed_top (f : LeafField L) :
    mixed ⊤ f = essSup (fun t => ENNReal.ofReal (size f t)) (volume.restrict T) := by
  rw [mixed,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
  simp only [Real.enorm_of_nonneg (size_nonneg f _)]

theorem mixed_null (hT : volume T = 0) (p : ℝ≥0∞) (f : LeafField L) :
    mixed p f = 0 := by
  rw [mixed,Measure.restrict_eq_zero.mpr hT,eLpNorm_measure_zero]

theorem mixed_empty {L : (∅ : Set ℝ) → Leaf} (p : ℝ≥0∞) (f : LeafField L) :
    mixed p f = 0 := mixed_null (measure_empty) p f

def heat (p : Profiles) (j : ℕ) (f : LeafField L) : LeafField L :=
  fun t => (L t).heat p j (f t)

def spectral (χ : Bands.Cutoff) (k : ℕ) (f : LeafField L) : LeafField L :=
  fun t => (L t).spectral χ k (f t)

structure Family (p : Profiles) (χ : Bands.Cutoff) where
  times : Set ℝ
  measurable : NullMeasurableSet times volume
  leaf : times → Leaf
  field : LeafField leaf
  heat_measurable : ∀ j, MeasurableSize (heat p j field)
  spectral_measurable : ∀ k, MeasurableSize (spectral χ k field)

namespace Family

variable {p : Profiles} {χ : Bands.Cutoff} (F : Family p χ)

def heatNorm (r : ℝ≥0∞) (j : ℕ) := mixed r (heat p j F.field)
def spectralNorm (r : ℝ≥0∞) (k : ℕ) := mixed r (spectral χ k F.field)

theorem null_norms (ht : volume F.times = 0) (r : ℝ≥0∞) (j k : ℕ) :
    F.heatNorm r j = 0 ∧ F.spectralNorm r k = 0 :=
  ⟨mixed_null ht _ _,mixed_null ht _ _⟩

theorem resolutions (t : F.times) :
    HasSum (fun j => heat p j F.field t) (F.field t) ∧
    HasSum (fun k => spectral χ k F.field t) (F.field t) :=
  ⟨(F.leaf t).heat_sum p _,(F.leaf t).spectral_sum χ _⟩

end Family
end Curvature.Heat.Resolution
