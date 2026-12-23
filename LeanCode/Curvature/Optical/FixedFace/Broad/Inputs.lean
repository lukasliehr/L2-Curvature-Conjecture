import Curvature.Optical.FixedFace.Broad.Charts
import Curvature.Optical.FixedFace.Ordinary.Energy

/-!
# The slab and face inputs of the broad angular estimates

**Definition** `st:fm114-1:broad-inputs`. The face bounds of item (iv) are imposed on every full
face of both branches, in the coordinates of every round orthonormal identification. They are the
bounds of the ordinary face data, since the essential suprema of the continuous ray norms are
suprema. The pair `c(K,Λ)`, `C(K,Λ)` of the ordinary energy is fixed before the slab.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Optical

open Angular (Sphere)
open NormalData (Sign)
open NormalizedPhase (AngularBasis)
open Planar (Base)
open Sharp (X)
open Sharp.Frame (SlabField Smooth)

namespace PlaneEnergy

variable {K s : ℝ} (H : PlaneEnergy K s) {r : ℕ} {F : SlabField 0 r}

/-- The norm `Q` with the essential supremum over y. -/
def essentialQ (F : SlabField 0 r) : ℝ≥0∞ :=
  essSup (fun y : X => eLpNorm (fun t => H.length F (t,y)) 2 (Sharp.time s)) volume

/-- The norm S with the essential supremum in time. -/
def essentialS (F : SlabField 0 r) : ℝ≥0∞ :=
  eLpNorm (fun y : X => essSup (fun t => ENNReal.ofReal (H.length F (t,y))) (Sharp.time s)) 2 volume

theorem essentialQ_eq (hF : Smooth s F) : H.essentialQ F = H.Q F := by
  have hc : Continuous fun y : X => eLpNorm (fun t => H.length F (t,y)) 2 (Sharp.time s) := by
    simp_rw [Sharp.time,← RayRepresentatives.rayL2_eLpNorm (H.length_continuous hF)]
    exact ENNReal.continuous_ofReal.comp
      (RayRepresentatives.continuous_rayL2 H.time.1.le (H.length_continuous hF))
  exact (iSup_eq_essSup fun y _ hy =>
    (isOpen_lt continuous_const hc).measure_ne_zero _ ⟨y,hy⟩).symm

theorem essentialS_eq (hF : Smooth s F) : H.essentialS F = H.S F := by
  refine congrArg (eLpNorm · 2 volume) (funext fun y => ?_)
  exact Sharp.Frame.time_essSup H.time.1 (ENNReal.continuous_ofReal.comp_continuousOn
    (RayRepresentatives.profile (H.length_continuous hF) y))

end PlaneEnergy

namespace FixedFace

/-- The threshold `c(K,Λ)` of `st:first-optical:fixed-ordinary:energy`. -/
def ordinaryThreshold (K Λ : ℝ) : ℝ :=
  if h : 1 ≤ K ∧ 1 ≤ Λ then (ordinary_energy K Λ h.1 h.2).choose else 1

/-- The constant `C(K,Λ)` of `st:first-optical:fixed-ordinary:energy`. -/
def ordinaryCost (K Λ : ℝ) : ℝ :=
  if h : 1 ≤ K ∧ 1 ≤ Λ then (ordinary_energy K Λ h.1 h.2).choose_spec.choose else 1

/-- The fixed pair of constants, chosen before the slab and its sizes. -/
theorem ordinary_constants {K Λ : ℝ} (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) :
    0 < ordinaryThreshold K Λ ∧ 0 < ordinaryCost K Λ ∧
    ∀ {S η : ℝ} {B : Lapse.Data S Λ η} {C : Charts B K} {v s h : ℝ} (F : OrdinaryFace C v s h),
      h ≤ ordinaryThreshold K Λ → ∀ {s' : ℝ} (hs : s' ∈ Ioc 0 s),
        let H := C.plane v (prefix_time F.time hs)
        C.ordinaryEnergy v (prefix_time F.time hs) H.ν ≤ ENNReal.ofReal (ordinaryCost K Λ * η) ∧
          C.ordinaryEnergy v (prefix_time F.time hs) H.μ ≤
            ENNReal.ofReal (ordinaryCost K Λ * η) := by
  rw [ordinaryThreshold,ordinaryCost,dif_pos ⟨hK,hΛ⟩,dif_pos ⟨hK,hΛ⟩]
  exact (ordinary_energy K Λ hK hΛ).choose_spec.choose_spec

/-- The full time interval of the slab. -/
theorem full {s Λ η : ℝ} (B : Lapse.Data s Λ η) : s ∈ Ioc 0 s := ⟨B.time.1,le_rfl⟩

/-- The six bounds of item (iv) on the full face at level z. The bulk norms are those of
`n dt dA_t`, the cap norms those of `dA_0` and the suprema in `raySize` are essential. -/
structure FaceInputs {K Λ s η : ℝ} {B : Lapse.Data s Λ η} (C : Charts B K) (z h : ℝ) : Prop where
  capMetric : eLpNorm (C.initialGradient z) 2 volume ≤ ENNReal.ofReal K
  bulkChi : (C.plane z (full B)).bulk (C.shear z) 2 +
      (C.plane z (full B)).bulk ((C.plane z (full B)).gradient (C.shear z)) 2 +
        (C.plane z (full B)).bulk ((C.plane z (full B)).DL (C.shear z)) 2 ≤ ENNReal.ofReal h
  raySize : (C.plane z (full B)).essentialQ (C.shear z) +
      (C.plane z (full B)).essentialQ (C.energyField z 2) +
        (C.plane z (full B)).essentialQ (C.energyField z 1) +
          (C.plane z (full B)).essentialQ (C.torsion z) ≤ ENNReal.ofReal h
  firstEnergySize : (C.plane z (full B)).E (C.shear z) + (C.plane z (full B)).E (C.torsion z) +
      (C.plane z (full B)).bulk (C.onFace z C.tau) ⊤ +
        (C.plane z (full B)).bulk (C.onFace z fun p => b B C.U p - 1) ⊤ ≤
          ENNReal.ofReal (h + K*η)
  goodFlux : ∑ i, eLpNorm (fun p => C.curvatureSizes z (full B) p i) 2 (C.plane z (full B)).ν ≤
      ENNReal.ofReal η
  capSize : (C.plane z (full B)).cap (C.shear z) 2 + (C.plane z (full B)).cap (C.shear z) 4 +
      (C.plane z (full B)).cap (C.torsion z) 2 + (C.plane z (full B)).cap (C.torsion z) 4 +
        (C.plane z (full B)).cap (C.sectionGradient z C.tau) 2 +
          (C.plane z (full B)).cap (C.onFace z C.mass) 2 +
            (C.plane z (full B)).cap (C.onFace z C.incomingLapse) 2 ≤ ENNReal.ofReal (K*η)

section Face

variable {K Λ s η : ℝ} {B : Lapse.Data s Λ η} {C : Charts B K} {z h : ℝ}

theorem raySize_eq (C : Charts B K) (z : ℝ) : (C.plane z (full B)).essentialQ (C.shear z) +
    (C.plane z (full B)).essentialQ (C.energyField z 2) +
      (C.plane z (full B)).essentialQ (C.energyField z 1) +
        (C.plane z (full B)).essentialQ (C.torsion z) =
    (C.plane z (full B)).Q (C.shear z) + (C.plane z (full B)).Q (C.energyField z 2) +
      (C.plane z (full B)).Q (C.energyField z 1) + (C.plane z (full B)).Q (C.torsion z) := by
  rw [PlaneEnergy.essentialQ_eq _ (C.shear_smooth z (full B)),
    PlaneEnergy.essentialQ_eq _ (C.energyField_smooth z (full B) 2),
    PlaneEnergy.essentialQ_eq _ (C.energyField_smooth z (full B) 1),
    PlaneEnergy.essentialQ_eq _ (C.torsion_smooth z (full B))]

/-- The six bounds are the ordinary face data on the full face. -/
theorem faceInputs_iff (hh : h ∈ Icc (0:ℝ) (1/1000)) : FaceInputs C z h ↔ OrdinaryFace C z s h := by
  constructor
  · intro F
    have hr := (raySize_eq C z).symm.trans_le F.raySize
    exact {
      time := full B
      small := hh
      metric := F.capMetric
      ray := (le_add_right (le_add_right (le_add_right le_rfl))).trans hr
      initial := (le_add_right (le_add_right (le_add_right (le_add_right (le_add_right
        le_rfl))))).trans F.capSize
      energy := F.bulkChi
      rays := hr
      energies := F.firstEnergySize
      curvature := F.goodFlux
      caps := F.capSize }
  · exact fun F =>
      ⟨F.metric,F.energy,(raySize_eq C z).trans_le F.rays,F.energies,F.curvature,F.caps⟩

end Face

/-- **Definition** `st:fm114-1:broad-inputs`. The slab, the signed phases, the lapse data and the
bounds on all full faces `{U = z}` of both branches at all angles. -/
structure BroadInputs (K Λ s h η : ℝ) extends SlabInputs K Λ s h η where
  faceData : ∀ (σ : Sign) {θ : Sphere} (a : AngularBasis θ) (z : ℝ),
    FaceInputs (toSlabInputs.chart σ a) z h
  ordinarySmall : h + √η ≤ ordinaryThreshold K Λ

namespace BroadInputs

variable {K Λ s h η : ℝ} (I : BroadInputs K Λ s h η) (σ : Sign) {θ : Sphere} (a : AngularBasis θ)
  (z : ℝ)

/-- Every full face carries ordinary face data. -/
theorem face : OrdinaryFace (I.chart σ a) z s h := (faceInputs_iff I.small).mp (I.faceData σ a z)

/-- The ordinary energy with the fixed constants on every face and all shorter faces. -/
theorem energy {s' : ℝ} (hs : s' ∈ Ioc 0 s) :
    let H := (I.chart σ a).plane z (prefix_time (full I.slab) hs)
    (I.chart σ a).ordinaryEnergy z (prefix_time (full I.slab) hs) H.ν ≤
        ENNReal.ofReal (ordinaryCost K Λ * η) ∧
      (I.chart σ a).ordinaryEnergy z (prefix_time (full I.slab) hs) H.μ ≤
        ENNReal.ofReal (ordinaryCost K Λ * η) :=
  (ordinary_constants I.one_le I.slab.one).2.2 (I.face σ a z)
    ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans I.ordinarySmall) hs

end BroadInputs

end FixedFace

end Curvature.Optical
