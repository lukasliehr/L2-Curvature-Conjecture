import Curvature.Regional.Norms.Smooth

/-!
# Sections on a Borel region and full-face flux

Definition 120.11 (`st:global-maximal:regional-norms`). The use of
total functions is immaterial. Two extensions agreeing on the region
have identical sizes for every individual slice and face. For actual
curvature, restriction is bounded by the joint (R1) estimate.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Regional

open Registration
open Extension.Classical (Choices Setup ReferenceData)
open Angular (Sphere)
local notation "A" => 𝓡∂ 4

variable {terminal : Bool} {R : UnitSlab terminal} {m n : ℕ}
    {D : Set R.M} {W V : Field R (m+1)}

open scoped Classical in
def extend (D : Set R.M) (F : ∀ p : D, Tensor (TangentSpace A p.val) 0 m) : Field R m :=
  fun p => if h : p ∈ D then F ⟨p,h⟩ else 0

theorem extend_on (F : ∀ p : D, Tensor (TangentSpace A p.val) 0 m) (p : D) :
    extend D F p.val = F p := by simp [extend,p.property]

theorem extend_continuous (F : ∀ p : D, Tensor (TangentSpace A p.val) 0 m)
    (h : ∀ j, Continuous fun p : D =>
      Tensor.components (R.C.frame p.val) 0 m (F p) (Fin.elim0,j)) :
    ContinuousFieldOn R (extend D F) D := by
  intro j
  refine continuousOn_iff_continuous_restrict.mpr ((h j).congr (fun p => ?_))
  rw [restrict_apply,extend_on]

theorem energy_congr (hd : MeasurableSet D) (hw : ∀ p ∈ D, W p = V p) :
    energy R W D = energy R V D := by
  apply iSup_congr
  intro s
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem (hd.preimage (measurable_subtype_coe (p := fun p => R.τ p = s.val)))]
    with p hp
  exact congrArg (R.C.metric.observerNorm (normal_unit (R.C.timelike p.val))) (hw p.val hp)

theorem face_congr (hd : MeasurableSet D) (hw : ∀ p ∈ D, W p = V p)
    (P : UnitPhase R) (θ : Sphere) (v : ℝ) :
    faceNorm P W D θ v = faceNorm P V D θ v := by
  have hm : MeasurableSet ((Subtype.val : P.face θ v → R.M) ⁻¹' D) :=
    hd.preimage measurable_subtype_coe
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem hm] with p hp
  simp only [faceLength,length,inserted,hw p.val hp]

theorem flux_congr (hd : MeasurableSet D) (hw : ∀ p ∈ D, W p = V p) (ph : Fin n → UnitPhase R) :
    flux ph W D = flux ph V D :=
  iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => face_congr hd hw _ _ _

theorem curvature_bound {c : Choices} {s : Setup c} {d : ReferenceData s} {C η : ℝ}
    (Z : ReferenceSlab d terminal C η) (D : Set Z.R.M) :
    energy Z.R (Z.R.C.metric.jetTensor 0) D +
      flux Z.phases (Z.R.C.metric.jetTensor 0) D ≤ ENNReal.ofReal (C * η) := by
  refine le_trans (add_le_add ?_ ?_) Z.bounds.curvature
  · exact iSup_mono fun i =>
      eLpNorm_mono_measure (Z.R.slab.curvatureLength ∘ Z.R.j i) Measure.restrict_le_self
  · refine iSup_mono fun i => iSup_mono fun θ => iSup_mono fun v => ?_
    exact eLpNorm_mono_measure (fun p : (Z.phases i).face θ v =>
      (Z.phases i).fluxLength θ p.val) Measure.restrict_le_self

end Curvature.Regional
