import Curvature.Aggregation.Prepared.SectorFields
import Curvature.Aggregation.PrefixDomain.CapScalar

/-!
# The geometric bounds of the individual caps

Lemma `st:fd147-3:domain`, the record of `st:fm144-1:geometry-cap-input` on an individual cap. The
norms `L²(dt)` on the rays, the own norms, the first derivatives and the lapse row are estimates of
the prefix on whole faces. The increments of `τ,χ,d` from the centre and the cut torsion are those
of the common buffer at the radius of the cap, and the split of the trace-free shear is the one of
the transport record, with its Borel fields.
-/

open MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation

open Angular (Space Sphere)
open CapInputs (CapField ChartedSlab SlopeField)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open PrefixData (CapRecord)
open TransportCap (Plane)

namespace CapInputs.ChartedSlab

variable {S Kg : ℝ} (G : ChartedSlab S Kg) {q : Event} (hq : q.1 ∈ Icc 0 S)
include hq

/-- The jump of `χ` between two angles, in the observer length. -/
theorem jump_chi (θ θ' : Sphere) : G.increment .chi q θ θ' =
    PhaseSlab.size G.slab q (two ((G.phase.jet q θ).chi - (G.phase.jet q θ').chi)) := by
  have h (θ : Sphere) (m : Fin 2 → Event) (i : Fin 2) (hi : m i = G.slab.T q) :
      two (G.phase.jet q θ).chi m = 0 := by
    have hl := G.phase.laws hq (mem_univ θ)
    refine PrefixData.screen_time G.phase hq θ (ContinuousMultilinearMap.ext fun m => ?_) m i hi
    change (G.phase.jet q θ).chi ((G.phase.jet q θ).proj (m 0)) ((G.phase.jet q θ).proj (m 1)) =
      (G.phase.jet q θ).chi (m 0) (m 1)
    rw [hl.chi_proj_left,hl.chi_proj_right]
  refine Eq.symm ((Canonical.size_slice (D := G.slab) hq fun m i hi => ?_).trans rfl)
  change two (G.phase.jet q θ).chi m - two (G.phase.jet q θ').chi m = 0
  rw [h θ m i hi,h θ' m i hi,sub_zero]

/-- The jump of `ζ` between two angles, in the observer length. -/
theorem jump_zeta (θ θ' : Sphere) : G.increment .zeta q θ θ' =
    PhaseSlab.size G.slab q (one ((G.phase.jet q θ).zeta - (G.phase.jet q θ').zeta)) := by
  have h (θ : Sphere) : (G.phase.jet q θ).zeta (G.slab.T q) = 0 := by
    have hl := G.phase.laws hq (mem_univ θ)
    have hT : (G.phase.jet q θ).proj (G.slab.T q) = 0 := hl.proj_T
    rw [← hl.zeta_proj,hT,map_zero]
  refine Eq.symm ((Canonical.size_slice (D := G.slab) hq fun m i hi => ?_).trans rfl)
  have hm : m 0 = G.slab.T q := by
    rw [← hi]
    exact congrArg m (Subsingleton.elim _ _)
  change (G.phase.jet q θ).zeta (m 0) - (G.phase.jet q θ').zeta (m 0) = 0
  rw [hm,h θ,h θ',sub_zero]

end CapInputs.ChartedSlab

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

/-- The increments from the centre on one closed cap, with the constant `a`. -/
structure CapChoice.Increments {C : PrefixChoices p} {S η : ℝ} {Z : SignedPrefix C S η}
    (s : CapChoice Z) (a : ℝ) : Prop where
  fields : ∀ F ∈ ({.tau,.chi,.d} : Set CapField), Z.charted.own ((Z.system s.j).B s.ν) 2
    (fun q θ => Z.charted.increment F q θ s.ν) ≤ ENNReal.ofReal (a * η * C.caps.δ s.j)
  torsion : Z.charted.own ((Z.system s.j).B s.ν) 2
    (fun q θ => C.χ₀ q.2 * Z.charted.increment .zeta q θ s.ν) ≤
      ENNReal.ofReal (a * η * √(C.caps.δ s.j))

section Sector

variable {C : OpticalChoices p} {S η h : ℝ} {Z : SignedPrefix C.toPrefixChoices S η}
    {E : SectorDatum C Z h} {T : AngularTests} (H : E.Estimates T) (s : CapChoice Z)

/-- A bound for the own norm of a field bounds the norm of a function with the same length on every
face. -/
theorem SignedPrefix.face_own {C : PrefixChoices p} (Z : SignedPrefix C S η) {F F' : Event → ℝ}
    {N : ℝ≥0∞} {θ : Sphere} (hF : ∀ q : Event, q.1 ∈ Icc 0 S → |F q| ≤ |F' q|)
    (hN : Z.opticalSlab.ownNorm 2 θ (fun q => ‖F' q‖ₑ) ≤ N) (v : ℝ) :
    eLpNorm F 2 (Z.faceMeasure v θ) ≤ N := by
  refine (Z.charted.face_mono (F' := F') θ (fun q hq => hF q hq) v 2).trans ?_
  exact ((eLpNorm_enorm F').symm.trans_le (le_iSup (fun v => eLpNorm (fun q => ‖F' q‖ₑ) 2
    (PhaseSlab.face Z.phase v θ)) v)).trans hN

include H

/-- The increments of `τ,χ,d`, since the radius of the caps is at most `c_F`. -/
theorem SectorDatum.Estimates.capFields (F : CapField) (hF : F ∈ ({.tau,.chi,.d} : Set CapField)) :
    Z.charted.own ((Z.system s.j).B s.ν) 2 (fun q θ => Z.charted.increment F q θ s.ν) ≤
      ENNReal.ofReal (T.sym * η * C.caps.δ s.j) := by
  refine iSup₂_le fun θ hθ => iSup_le fun v => ?_
  obtain ⟨g₁,g₂,g₃⟩ := H.increments (E.radius T s.j s.ν).2.2 ((Z.system s.j).mem_B.mp hθ)
  rcases hF with rfl | rfl | rfl
  · refine Z.face_own (F' := fun q => Z.tau q θ - Z.tau q s.ν) (fun q hq => ?_)
      (le_self_add.trans g₁) v
    change |Z.charted.increment .tau q θ s.ν| ≤ _
    rw [Z.charted.increment_tau hq,abs_abs]
    exact le_rfl
  · refine Z.face_own (F' := fun q => PhaseSlab.size Z.datum.slab q
      (two ((Z.phase.jet q θ).chi - (Z.phase.jet q s.ν).chi))) (fun q hq => ?_) g₂ v
    change |Z.charted.increment .chi q θ s.ν| ≤ _
    rw [Z.charted.jump_chi hq]
    exact le_rfl
  · refine Z.face_own (F' := fun q => (Z.phase.jet q θ).d - (Z.phase.jet q s.ν).d)
      (fun q hq => ?_) (le_self_add.trans g₃) v
    change |Z.charted.increment .d q θ s.ν| ≤ _
    rw [Z.charted.increment_d hq,abs_abs]
    exact le_rfl

/-- The cut torsion at the radius of the caps. -/
theorem SectorDatum.Estimates.capTorsion : Z.charted.own ((Z.system s.j).B s.ν) 2
    (fun q θ => C.χ₀ q.2 * Z.charted.increment .zeta q θ s.ν) ≤
      ENNReal.ofReal (T.half * η * √(C.caps.δ s.j)) := by
  refine iSup₂_le fun θ hθ => iSup_le fun v => ?_
  obtain ⟨-,g⟩ := H.torsion s.j hθ
  rw [Real.sqrt_eq_rpow]
  refine Z.face_own (F' := fun q => PhaseSlab.size Z.datum.slab q (one (C.χ₀ q.2 •
    ((Z.phase.jet q θ).zeta - (Z.phase.jet q s.ν).zeta)))) (fun q hq => ?_) g v
  have h₃ : (one (C.χ₀ q.2 • ((Z.phase.jet q θ).zeta - (Z.phase.jet q s.ν).zeta)) :
      Event [×1]→L[ℝ] ℝ) = C.χ₀ q.2 • one ((Z.phase.jet q θ).zeta - (Z.phase.jet q s.ν).zeta) :=
    ContinuousMultilinearMap.ext fun m => rfl
  change |C.χ₀ q.2 * Z.charted.increment .zeta q θ s.ν| ≤ _
  rw [Z.charted.jump_zeta hq,h₃,PhaseSlab.size_smul,abs_of_nonneg (C.range q.2).1]
  exact le_rfl

/-- The increments on every cap follow from the estimates of the common buffer. -/
theorem SectorDatum.Estimates.capIncrements {a : ℝ} (h₁ : T.sym ≤ a) (h₂ : T.half ≤ a) :
    s.Increments a := by
  have hη : 0 ≤ η := Z.size.1.le
  have hδ : 0 ≤ C.caps.δ s.j := (C.caps.δ_mem s.j).1.le
  exact ⟨fun F hF => (H.capFields s F hF).trans (ENNReal.ofReal_le_ofReal (by gcongr)),
    (H.capTorsion s).trans (ENNReal.ofReal_le_ofReal (by gcongr))⟩

end Sector
end Curvature.Aggregation
