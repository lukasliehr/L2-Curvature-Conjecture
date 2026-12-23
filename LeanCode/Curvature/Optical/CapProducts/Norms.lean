import Curvature.Optical.Buffer.FixedData

/-!
# The norms of a fixed cap

Definition `st:fd136-4:fixed-data`. The norms of an amplitude and of a field depend only on the
lengths on the slab and on the cap. They are monotone, homogeneous and subadditive.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Angular (Space Sphere)
open Buffer Buffer.FixedData
open PhaseSlab (sliceVolume flatVolume slabVolume sectionArea face)
open PhaseSlab.OpticalSlab (face_mem section_le_secNorm secNorm_le)

/-- The points of the slab. -/
abbrev region (S : ℝ) : Set (ℝ × Space) := Icc (0:ℝ) S ×ˢ univ

variable {q : FixedChoices} {S η : ℝ} (D : FixedData q S η) {F F' : ℝ × Space → Sphere → ℝ≥0∞}
    {H H' : ℝ × Space → ℝ≥0∞} {t : ℝ}

/-! ### Amplitudes -/

theorem secNorm_le_sectionNorm {θ : Sphere} (hθ : θ ∈ D.cap) :
    D.toOpticalSlab.secNorm 2 θ (fun p => F p θ) ≤ D.sectionNorm F :=
  le_iSup₂ (f := fun θ (_ : θ ∈ D.cap) => D.toOpticalSlab.secNorm 2 θ fun p => F p θ) θ hθ

theorem ownNorm_le_faceNorm {θ : Sphere} (hθ : θ ∈ D.cap) :
    D.toOpticalSlab.ownNorm 2 θ (fun p => F p θ) ≤ D.faceNorm F :=
  le_iSup₂ (f := fun θ (_ : θ ∈ D.cap) => D.toOpticalSlab.ownNorm 2 θ fun p => F p θ) θ hθ

theorem secNorm_mono {θ : Sphere} {f g : ℝ × Space → ℝ≥0∞} (h : ∀ p ∈ region S, f p ≤ g p) :
    D.toOpticalSlab.secNorm 2 θ f ≤ D.toOpticalSlab.secNorm 2 θ g := by
  refine secNorm_le fun t ht v => ?_
  refine le_trans (eLpNorm_mono_enorm fun x => ?_)
    (section_le_secNorm (Q := D.toOpticalSlab) (p := 2) (θ := θ) (F := g) ht v)
  exact h (t,x) ⟨ht,mem_univ x⟩

theorem ownNorm_mono {θ : Sphere} {f g : ℝ × Space → ℝ≥0∞} (h : ∀ p ∈ region S, f p ≤ g p) :
    D.toOpticalSlab.ownNorm 2 θ f ≤ D.toOpticalSlab.ownNorm 2 θ g := by
  refine iSup_mono fun v => eLpNorm_mono_enorm_ae ?_
  filter_upwards [face_mem (Q := D.toOpticalSlab) v θ] with p hp using h p hp

theorem sectionNorm_mono (h : ∀ p ∈ region S, ∀ θ ∈ D.cap, F p θ ≤ F' p θ) :
    D.sectionNorm F ≤ D.sectionNorm F' :=
  iSup₂_mono fun θ hθ => secNorm_mono D fun p hp => h p hp θ hθ

theorem faceNorm_mono (h : ∀ p ∈ region S, ∀ θ ∈ D.cap, F p θ ≤ F' p θ) :
    D.faceNorm F ≤ D.faceNorm F' :=
  iSup₂_mono fun θ hθ => ownNorm_mono D fun p hp => h p hp θ hθ

theorem sectionNorm_congr (h : ∀ p ∈ region S, ∀ θ ∈ D.cap, F p θ = F' p θ) :
    D.sectionNorm F = D.sectionNorm F' :=
  (sectionNorm_mono D fun p hp θ hθ => (h p hp θ hθ).le).antisymm
    (sectionNorm_mono D fun p hp θ hθ => (h p hp θ hθ).ge)

theorem faceNorm_congr (h : ∀ p ∈ region S, ∀ θ ∈ D.cap, F p θ = F' p θ) :
    D.faceNorm F = D.faceNorm F' :=
  (faceNorm_mono D fun p hp θ hθ => (h p hp θ hθ).le).antisymm
    (faceNorm_mono D fun p hp θ hθ => (h p hp θ hθ).ge)

/-! ### Fields -/

theorem sliceNorm_mono (ht : t ∈ Icc 0 S) (h : ∀ p ∈ region S, H p ≤ H' p) :
    D.sliceNorm t H ≤ D.sliceNorm t H' :=
  eLpNorm_mono_enorm fun x => h (t,x) ⟨ht,mem_univ x⟩

theorem sliceNorm_congr (ht : t ∈ Icc 0 S) (h : ∀ p ∈ region S, H p = H' p) :
    D.sliceNorm t H = D.sliceNorm t H' :=
  congrArg (fun f => eLpNorm f 2 _) (funext fun x => h (t,x) ⟨ht,mem_univ x⟩)

theorem flat_mem : ∀ᵐ p ∂flatVolume D.slab, p ∈ region S :=
  ae_iff.mpr (PhaseSlab.flatVolume_compl D.slab)

theorem bulk_mem : ∀ᵐ p ∂slabVolume D.slab, p ∈ region S :=
  (withDensity_absolutelyContinuous _ _).ae_le (flat_mem D)

theorem flatNorm_mono (h : ∀ p ∈ region S, H p ≤ H' p) : D.flatNorm H ≤ D.flatNorm H' :=
  eLpNorm_mono_enorm_ae ((flat_mem D).mono h)

theorem bulkNorm_mono (h : ∀ p ∈ region S, H p ≤ H' p) : D.bulkNorm H ≤ D.bulkNorm H' :=
  eLpNorm_mono_enorm_ae ((bulk_mem D).mono h)

theorem flatNorm_congr (h : ∀ p ∈ region S, H p = H' p) : D.flatNorm H = D.flatNorm H' :=
  eLpNorm_congr_ae ((flat_mem D).mono h)

theorem bulkNorm_congr (h : ∀ p ∈ region S, H p = H' p) : D.bulkNorm H = D.bulkNorm H' :=
  eLpNorm_congr_ae ((bulk_mem D).mono h)

/-- The measure `dV = n dV₀` is at most `dV₀`. -/
theorem bulk_le_flat (H : ℝ × Space → ℝ≥0∞) : D.bulkNorm H ≤ D.flatNorm H := by
  refine eLpNorm_mono_measure H ?_
  rw [PhaseSlab.slabVolume_eq]
  refine (withDensity_mono (g := fun _ => 1) (.of_forall fun p => ?_)).trans_eq withDensity_one
  refine ENNReal.ofReal_le_one.mpr ?_
  by_cases hp : p ∈ PhaseSlab.space (Time.Domain.closedInterval D.pos) Space
  · rw [indicator_of_mem hp]
    exact (D.lapse p.1 hp.1 p.2).2
  · rw [indicator_of_notMem hp]
    exact zero_le_one

end Curvature.Optical.CapProducts
