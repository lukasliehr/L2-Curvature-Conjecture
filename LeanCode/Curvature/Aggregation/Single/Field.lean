import Curvature.Aggregation.Prepared.Margins
import Curvature.Aggregation.SignedPrefix.Face
import Curvature.Aggregation.SignedPrefix.Pairs
import Curvature.Aggregation.Single.Turns
import Curvature.FIO.Face.Lengths

/-!
# Field (3) of a prepared prefix, section bounds and separation

Definition `st:angular:single`. The constants `1 ≤ K_f ≤ K_ch ≤ A` precede the aperture `c_*`, which
satisfies `c_* ≤ (128K_ch²)⁻¹` and the margin of degree four at the fixed threshold `r_*`. On every
section, also at both time faces, the `L²(dA_t)` norms of `∇_PN` and `∇_NN` have the sum at most
`K_fη`. For every separated pair of centres of the same `Γ(Ω)` the normals at any two angles of the
union of the two closed caps have a chord comparable with the one of the angles, with the constant
`K_ch`, and a nonnegative product.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open FIO.Face (thetaLength turnLength)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (BufferSlab)
open Optical.CapProducts (joint_tensor_on)
open Optical.MassiveShear (chi_screen eta_screen)
open PrefixData (normalTurnLength screenTurnLength)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ}

/-- **Definition** `st:angular:single`. The section bounds and the separation of a signed prefix on
its increasing branch, with the section bound `K_f` of the ordinary face data, the chord constant
`K_ch` and the base `A`. The ranges `c_* ≤ 1/8` and `r_* ≥ 1` belong to the cap constants. -/
structure SectionField (X : SignedPrefix C S η) (Kf Kch A : ℝ) : Prop where
  /-- `1 ≤ K_f ≤ K_ch ≤ A`, `c_* ≤ (128K_ch²)⁻¹` and `6(2max(1,A,K_ch))c_*/r_* ≤ (100K_ch³)⁻¹`. -/
  margins : Margins C.caps Kf Kch A
  /-- `‖∇_PN‖_{L²(P)} + ‖∇_NN‖_{L²(P)} ≤ K_fη` with `dA_t` on every section `P = P_{t,v,ω}`. -/
  sections : ∀ t ∈ Icc 0 S, ∀ (v : ℝ) (θ : Sphere),
    eLpNorm (fun x => screenTurnLength X.phase θ (t,x)) 2 (X.area t v θ) +
      eLpNorm (fun x => normalTurnLength X.phase θ (t,x)) 2 (X.area t v θ) ≤
        ENNReal.ofReal (Kf * η)
  /-- For both orders `o` of a separated pair of centres of the same `Γ(Ω)`, any two angles
  `α, α'` of the union of the two closed caps and every point of the closed slab,
  `K_ch⁻¹|α-α'| ≤ |N_α-N_α'|_{g_t} ≤ K_ch|α-α'|` and `g_t(N_α,N_α') ≥ 0`. -/
  chord : ∀ (j : ℕ) (k : Fin C.caps.K₀), ∀ o ∈ (X.system j).orderedPairs ((X.system j).Ω k),
    ∀ α ∈ (X.system j).B o.1 ∪ (X.system j).B o.2, ∀ α' ∈ (X.system j).B o.1 ∪ (X.system j).B o.2,
    ∀ q : ℝ × Space, q.1 ∈ Icc 0 S →
      Kch⁻¹ * ‖(α : Space) - α'‖ ≤ X.datum.slab.length q (X.N q α - X.N q α') ∧
      X.datum.slab.length q (X.N q α - X.N q α') ≤ Kch * ‖(α : Space) - α'‖ ∧
      0 ≤ X.datum.slab.slice q (X.N q α) (X.N q α')

/-- The slab and the phase of a signed prefix with the comparison constant of its choices. -/
def SignedPrefix.comparedSlab (X : SignedPrefix C S η) : BufferSlab S C.K where
  toOpticalSlab := X.opticalSlab
  S_le := X.datum.le_one
  one_le_Λ := C.one_le_K
  vacuum := X.datum.vacuum
  maximal := X.datum.maximal
  lapse := X.lapse
  lower t ht x v := (X.compared (t,x) ht v).1
  upper t ht x v := (X.compared (t,x) ht v).2

/-! ### The lengths on the slab -/

section Lengths
variable (X : SignedPrefix C S η) (θ : Sphere)

/-- On the slab `|∇_PN| = |χ + k_P|`, and `|∇N|² = |∇_PN|² + |∇_NN|²` for the full derivative. -/
theorem SignedPrefix.turn_lengths {q : ℝ × Space} (hq : q.1 ∈ Icc 0 S) :
    screenTurnLength X.phase θ q = thetaLength X.phase θ q ∧
      normalTurnLength X.phase θ q = turnLength X.phase θ q ∧
      X.normalSlope q θ ^ 2 =
        screenTurnLength X.phase θ q ^ 2 + normalTurnLength X.phase θ q ^ 2 :=
  ⟨Single.screenTurnLength_eq X.phase θ hq,rfl,Single.fullTurn_sq X.phase θ hq⟩

/-- The lengths of `∇_PN` and `∇_NN` are continuous on the closed slab. -/
theorem SignedPrefix.turn_continuous :
    ContinuousOn (screenTurnLength X.phase θ) (Icc 0 S ×ˢ univ) ∧
      ContinuousOn (normalTurnLength X.phase θ) (Icc 0 S ×ˢ univ) := by
  have h₁ : ContinuousOn (thetaLength X.phase θ) (Icc 0 S ×ˢ univ) := by
    have e₁ := chi_screen X.comparedSlab.phase
    have e₂ := eta_screen X.comparedSlab.phase
    have h₀ := FIO.Face.family_size X.comparedSlab
      ((joint_tensor_on X.comparedSlab e₁.smooth).add (joint_tensor_on X.comparedSlab e₂.smooth))
    refine (FIO.Face.at_angle h₀ θ).congr fun q hq => ?_
    have h₁ : pull (X.phase.proj q θ) (two (X.phase.jet q θ).chi + two (X.phase.jet q θ).eta) =
        two (X.phase.jet q θ).chi + two (X.phase.jet q θ).eta :=
      congrArg₂ (· + ·) (e₁.screen q hq.1 θ (mem_univ θ)) (e₂.screen q hq.1 θ (mem_univ θ))
    refine (congrArg (X.phase.size q θ) (map_add two _ _)).trans ?_
    exact (FixedFace.size_screen hq.1 (mem_univ θ) h₁).symm
  have h₂ : ContinuousOn (screenTurnLength X.phase θ) (Icc 0 S ×ˢ univ) :=
    h₁.congr fun q hq => (X.turn_lengths θ hq.1).1
  have h₃ : ContinuousOn (fun q => X.normalSlope q θ) (Icc 0 S ×ˢ univ) := by
    refine (FIO.Face.at_angle (FIO.Face.turn_size X.comparedSlab) θ).congr fun q hq => ?_
    refine congrArg (fun F => PhaseSlab.size X.datum.slab q (two F))
      (ContinuousLinearMap.ext fun Y => ContinuousLinearMap.ext fun Z => ?_)
    change X.datum.slab.slice q (PhaseSlab.covE X.datum.slab q (fun q => X.N q θ) ((0:ℝ),Y.2)) Z.2 =
      PhaseSlab.observer X.datum.slab q ((0:ℝ),
        PhaseSlab.covE X.datum.slab q (fun q => X.N q θ) ((0:ℝ),Y.2)) Z
    rw [PhaseSlab.observer_split X.datum.slab hq.1]
    ring
  refine ⟨h₂,((h₃.pow 2).sub (h₂.pow 2)).sqrt.congr fun q hq => ?_⟩
  have h₄ : 0 ≤ normalTurnLength X.phase θ q := Real.sqrt_nonneg _
  change _ = √(X.normalSlope q θ ^ 2 - screenTurnLength X.phase θ q ^ 2)
  rw [(X.turn_lengths θ hq.1).2.2,add_sub_cancel_left,Real.sqrt_sq h₄]

end Lengths

namespace SectionField

variable {X : SignedPrefix C S η} {Kf Kch A : ℝ} (h : SectionField X Kf Kch A)
include h

/-- The bounds of the full derivative on the sections. -/
theorem slope_section {t : ℝ} (ht : t ∈ Icc 0 S) (v : ℝ) (θ : Sphere) :
    eLpNorm (fun x => X.normalSlope (t,x) θ) 2 (X.area t v θ) ≤ ENNReal.ofReal (Kf * η) := by
  obtain ⟨h₁,h₂⟩ := X.turn_continuous θ
  have hc {f : ℝ × Space → ℝ} (hf : ContinuousOn f (Icc 0 S ×ˢ univ)) :
      AEStronglyMeasurable (fun x => f (t,x)) (X.area t v θ) :=
    (hf.comp_continuous (Continuous.prodMk_right t)
      fun x => ⟨ht,mem_univ x⟩).aestronglyMeasurable
  refine (eLpNorm_mono_real fun x => ?_).trans
    ((eLpNorm_add_le (hc h₁) (hc h₂) one_le_two).trans (h.sections t ht v θ))
  obtain ⟨-,-,h₃⟩ := X.turn_lengths θ (q := (t,x)) ht
  have h₄ : 0 ≤ screenTurnLength X.phase θ (t,x) := PhaseSlab.size_nonneg X.datum.slab _
  have h₅ : 0 ≤ normalTurnLength X.phase θ (t,x) := Real.sqrt_nonneg _
  have h₆ : 0 ≤ X.normalSlope (t,x) θ := PhaseSlab.size_nonneg X.datum.slab _
  rw [Real.norm_of_nonneg h₆]
  refine le_of_sq_le_sq (h₃.trans_le ?_) (add_nonneg h₄ h₅)
  change _ ≤ (screenTurnLength X.phase θ (t,x) + normalTurnLength X.phase θ (t,x)) ^ 2
  nlinarith [mul_nonneg h₄ h₅]

/-- The section bounds in `L²(dt dA_t)` of every face. -/
theorem faces (v : ℝ) (θ : Sphere) :
    X.faceNorm v θ (thetaLength X.phase θ) ≤ ENNReal.ofReal (Kf * η) ∧
      X.faceNorm v θ (turnLength X.phase θ) ≤ ENNReal.ofReal (Kf * η) := by
  obtain ⟨h₁,h₂⟩ := X.turn_continuous θ
  have h₃ : X.comparedSlab.SliceBound θ (screenTurnLength X.phase θ) (Kf * η) :=
    fun t ht v => le_self_add.trans (h.sections t ht v θ)
  have h₄ : X.comparedSlab.SliceBound θ (normalTurnLength X.phase θ) (Kf * η) :=
    fun t ht v => le_add_self.trans (h.sections t ht v θ)
  refine ⟨(eLpNorm_congr_ae ?_).trans_le (h₃.face h₁ v),h₄.face h₂ v⟩
  exact (PhaseSlab.face_ae X.phase (mem_univ θ) v).mono fun q hq =>
    (X.turn_lengths θ hq.1).1.symm

/-- The comparison across the two caps of a separated pair, for the length `|D|` and the product
`s` of `st:PIV-B2:setting` in both orders. -/
theorem across {j : ℕ} {k : Fin C.caps.K₀} {ν ν' : Sphere}
    (hν : ν ∈ (X.system j).centres ((X.system j).Ω k))
    (hν' : ν' ∈ (X.system j).centres ((X.system j).Ω k)) (hs : (X.system j).Separated ν ν')
    {α α' : Sphere} (hα : α ∈ (X.system j).B ν) (hα' : α' ∈ (X.system j).B ν')
    {q : ℝ × Space} (hq : q.1 ∈ Icc 0 S) :
    (Kch⁻¹ * ‖(α : Space) - α'‖ ≤ Canonical.gap X.phase q α α' ∧
      Canonical.gap X.phase q α α' ≤ Kch * ‖(α : Space) - α'‖ ∧
      0 ≤ Canonical.s X.phase q α α') ∧
    Kch⁻¹ * ‖(α' : Space) - α‖ ≤ Canonical.gap X.phase q α' α ∧
      Canonical.gap X.phase q α' α ≤ Kch * ‖(α' : Space) - α‖ ∧
      0 ≤ Canonical.s X.phase q α' α := by
  have ho := CapSystem.mem_orderedPairs.mpr ⟨hν,hν',hs⟩
  exact ⟨h.chord j k (ν,ν') ho α (.inl hα) α' (.inr hα') q hq,
    h.chord j k (ν,ν') ho α' (.inr hα') α (.inl hα) q hq⟩

end SectionField
end Curvature.Aggregation
