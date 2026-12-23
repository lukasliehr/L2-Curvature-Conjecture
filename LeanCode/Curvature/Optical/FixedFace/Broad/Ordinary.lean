import Curvature.Optical.FixedFace.Broad.Inputs
import Curvature.Optical.FixedFace.EnergyProjections
import Curvature.Optical.FixedFace.Ordinary.Quotient

/-!
# Ordinary energy in the broad optical labels

`st:fb115-1:broad-ordinary`. The full faces of the broad inputs carry ordinary face data with the
constants fixed in the record, so the unweighted ordinary energy and the energy projections apply.
The time suprema are essential suprema, which agree with the pointwise ones for smooth fields. The
quartic norms follow from the first energy.
-/

open Filter Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.FixedFace

open Angular (Sphere)
open MeasureTheory
open NormalData (Sign)
open NormalizedPhase (AngularBasis)
open Sharp.Frame (SlabField Smooth)

namespace Charts

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ} (hs : s ∈ Ioc 0 S)

/-- The ranks of the list `𝓕`. -/
def listRank : Fin 7 → ℕ := ![2,1,1,1,0,0,2]

/-- The ordered list `𝓕 = (χ,ζ,κ,κ̄,d,ν,k_P)` on the face. -/
def listField : (i : Fin 7) → SlabField 0 (listRank i)
  | 0 => C.shear v
  | 1 => C.torsion v
  | 2 => C.energyField v 0
  | 3 => C.energyField v 1
  | 4 => C.energyField v 2
  | 5 => C.energyField v 3
  | 6 => C.energyField v 4

include hs in
theorem listField_smooth (i : Fin 7) : Smooth s (C.listField v i) := by
  fin_cases i
  · exact C.shear_smooth v hs
  · exact C.torsion_smooth v hs
  · exact C.energyField_smooth v hs 0
  · exact C.energyField_smooth v hs 1
  · exact C.energyField_smooth v hs 2
  · exact C.energyField_smooth v hs 3
  · exact C.energyField_smooth v hs 4

/-- The left side of the unweighted estimate, with `E₀`, the bulk measure `dt dA_t` and the norms
`𝒯` with essential suprema in time. -/
def broadEnergy : ℝ≥0∞ :=
  let H := C.plane v hs
  H.E₀ (C.shear v) + H.E₀ (C.torsion v) + eLpNorm (H.length (C.incomingField v)) 2 H.μ +
    (H.essentialS (C.shear v) + H.essentialS (C.torsion v) +
      H.essentialS (C.sectionGradient v C.tau) + H.essentialS (C.onFace v C.mass) +
        H.essentialS (C.onFace v C.incomingTrace) + H.essentialS (H.DL (C.onFace v (b B C.U))) +
          H.essentialS (C.onFace v C.incomingLapse) +
            H.essentialS (C.sectionGradient v (b B C.U))) +
    (eLpNorm (H.length (C.sectionGradient v C.quotient)) 2 H.μ +
      eLpNorm (H.length (H.DL (C.onFace v C.quotient))) 2 H.μ +
        eLpNorm (H.length (C.onFace v fun p =>
          fderivWithin ℝ C.quotient (Lapse.slab S) p (Lbar B C.U p))) 2 H.μ)

theorem broadEnergy_eq : C.broadEnergy v hs = C.ordinaryEnergy v hs (C.plane v hs).μ := by
  simp only [broadEnergy,ordinaryEnergy]
  rw [PlaneEnergy.essentialS_eq _ (C.shear_smooth v hs),
    PlaneEnergy.essentialS_eq _ (C.torsion_smooth v hs),
    PlaneEnergy.essentialS_eq _ (C.sectionGradient_smooth v hs C.tau_smooth),
    PlaneEnergy.essentialS_eq _ (C.onFace_smooth v hs C.mass_smooth),
    PlaneEnergy.essentialS_eq _ (C.onFace_smooth v hs C.incomingTrace_smooth),
    PlaneEnergy.essentialS_eq _ (PlaneEnergy.DL_smooth _ (C.onFace_smooth v hs C.b_contDiff)),
    PlaneEnergy.essentialS_eq _ (C.onFace_smooth v hs C.incomingLapse_smooth),
    PlaneEnergy.essentialS_eq _ (C.sectionGradient_smooth v hs C.b_contDiff)]
  rfl

/-- The energy, the time supremum and the quartic norms of a list of face fields. -/
def firstNorms {r : ℕ} (F : SlabField 0 r) : ℝ≥0∞ :=
  let H := C.plane v hs
  H.E F + H.essentialS F + H.mixed F 4 + H.bulk F 4

/-- The time supremum of a term of the weighted ordinary energy bounds the four norms. -/
theorem firstNorms_le {r : ℕ} {F : SlabField 0 r} (hF : Smooth s F) {A : ℝ≥0∞}
    (hE : (C.plane v hs).E F ≤ A) (hS : (C.plane v hs).S F ≤ A) :
    C.firstNorms v hs F ≤ A + A + ENNReal.ofReal (PlaneEnergy.firstCost K) * A := by
  rw [firstNorms,PlaneEnergy.essentialS_eq _ hF,add_assoc]
  exact add_le_add (add_le_add hE hS)
    ((PlaneEnergy.first_four _ hF).trans (mul_le_mul_right hE _))

end Charts

/-- `st:fb115-1:broad-ordinary`. The constant depends on K and Λ alone. -/
theorem broad_ordinary (K Λ : ℝ) (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) : ∃ A : ℝ, 0 < A ∧
    ∀ {s h η : ℝ} (I : BroadInputs K Λ s h η) (σ : Sign) {θ : Sphere} (a : AngularBasis θ) (z : ℝ),
      let C := I.chart σ a
      let hs := full I.slab
      C.broadEnergy z hs ≤ ENNReal.ofReal (A*η) ∧
        ∑ i, C.firstNorms z hs (C.listField z i) +
          (C.plane z hs).essentialS (C.onFace z C.incomingLapse) ≤ ENNReal.ofReal (A*η) := by
  obtain ⟨c,hc,H⟩ := field_norms K Λ hK hΛ
  have h₁ := PlaneEnergy.firstCost_pos hK
  have h₂ := (ordinary_constants hK hΛ).2.1
  let A₁ := (2 + PlaneEnergy.firstCost K) * ordinaryCost K Λ
  refine ⟨2*A₁ + 5*c + ordinaryCost K Λ,by positivity,fun {s h η} I σ θ a z => ?_⟩
  intro C hs
  have hη := I.slab.range.1
  obtain ⟨e₁,e₂⟩ := I.energy σ a z hs
  change C.ordinaryEnergy z hs (C.plane z hs).ν ≤ _ at e₁
  change C.ordinaryEnergy z hs (C.plane z hs).μ ≤ _ at e₂
  have hA : 0 ≤ A₁ := by positivity
  refine ⟨(C.broadEnergy_eq z hs).trans_le (e₂.trans (ENNReal.ofReal_le_ofReal ?_)),?_⟩
  · nlinarith [mul_nonneg hA hη,mul_nonneg hc.le hη]
  have hf : ∀ {r : ℕ} {F : SlabField 0 r}, Smooth s F →
      (C.plane z hs).E F ≤ C.ordinaryEnergy z hs (C.plane z hs).ν →
      (C.plane z hs).S F ≤ C.ordinaryEnergy z hs (C.plane z hs).ν →
        C.firstNorms z hs F ≤ ENNReal.ofReal (A₁*η) := fun hF hE hS => by
    refine (C.firstNorms_le z hs hF (hE.trans e₁) (hS.trans e₁)).trans_eq ?_
    rw [← ENNReal.ofReal_mul h₁.le,← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have h₀ : C.firstNorms z hs (C.shear z) ≤ ENNReal.ofReal (A₁*η) :=
    hf (C.shear_smooth z hs)
      (le_add_right (le_add_right (le_add_right (le_add_right le_rfl))))
      (le_add_right (le_add_left (le_add_right (le_add_right (le_add_right (le_add_right
        (le_add_right (le_add_right (le_add_right le_rfl)))))))))
  have h₃ : C.firstNorms z hs (C.torsion z) ≤ ENNReal.ofReal (A₁*η) :=
    hf (C.torsion_smooth z hs)
      (le_add_right (le_add_right (le_add_right (le_add_left le_rfl))))
      (le_add_right (le_add_left (le_add_right (le_add_right (le_add_right (le_add_right
        (le_add_right (le_add_right (le_add_left le_rfl)))))))))
  have h₄ (i : Fin 5) : C.firstNorms z hs (C.energyField z i) ≤ ENNReal.ofReal (c*η) := by
    rw [Charts.firstNorms,PlaneEnergy.essentialS_eq _ (C.energyField_smooth z hs i),add_assoc]
    exact H s η I.slab C z s h (I.face σ a z).toFace (Or.inr (I.face σ a z).curvature) i
  have h₅ : (C.plane z hs).essentialS (C.onFace z C.incomingLapse) ≤
      ENNReal.ofReal (ordinaryCost K Λ * η) := by
    rw [PlaneEnergy.essentialS_eq _ (C.onFace_smooth z hs C.incomingLapse_smooth)]
    exact le_trans (le_add_right (le_add_left (le_add_right (le_add_left le_rfl)))) e₁
  have hs' : ∑ i, C.firstNorms z hs (C.listField z i) ≤ ENNReal.ofReal (2*(A₁*η) + 5*(c*η)) := by
    have h : ENNReal.ofReal (2*(A₁*η) + 5*(c*η)) = ENNReal.ofReal (A₁*η) + ENNReal.ofReal (A₁*η) +
        ENNReal.ofReal (c*η) + ENNReal.ofReal (c*η) + ENNReal.ofReal (c*η) +
          ENNReal.ofReal (c*η) + ENNReal.ofReal (c*η) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    rw [Fin.sum_univ_seven,h]
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h₀ h₃) (h₄ 0))
      (h₄ 1)) (h₄ 2)) (h₄ 3)) (h₄ 4)
  refine (add_le_add hs' h₅).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Curvature.Optical.FixedFace
