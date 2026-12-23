import Curvature.Main.Preparation

/-!
# A common size for both estimates

Lemma 137.39 (`st:ff208-1:registration`). One registration witness and one
size are fixed from the extension, the cap factor and the multiplier. Every
signed input at this size with its terminal estimates then serves the low
and the higher estimates, with the same radius function. No physical bound,
label manifold or development occurs in these choices.
-/

open Set
noncomputable section

namespace Curvature.Final

open Registration
open Extension.Classical (Choices Setup)
open Main (ExtensionData Preparation)
open Regional (bulkConstant)

universe u v w z a b

section Sizes

variable {c : Choices} {s : Setup c} {cStar Cext M ηh : ℝ}
    (W : Family.Witness.{u,v,w,z,a,b} s cStar Cext M)

/-- The size `η_f` with both smallness tests of the flux estimate. -/
def fluxSize : ℝ := min W.η₀ (min (4*M)⁻¹ (36 * bulkConstant (2*M))⁻¹)

/-- The common size `min (η_h, η_f, η_E, 1/C')`. -/
def commonSize (ηh : ℝ) : ℝ :=
  min ηh (min (fluxSize W) (min (Family.Energy.threshold W.F.C' M) (1/W.F.C')))

theorem bulkConstant_pos (hM : 1 ≤ M) : 0 < bulkConstant (2*M) := by
  have := Regional.trConstant_nonneg (show 1 ≤ 2*M by linarith)
  unfold bulkConstant
  positivity

theorem fluxSize_spec (hM : 1 ≤ M) : fluxSize W ∈ Ioc (0:ℝ) W.η₀ ∧
    2*M*fluxSize W ≤ 1/2 ∧ 36 * bulkConstant (2*M) * fluxSize W ≤ 1 := by
  have hb := bulkConstant_pos hM
  have hm : 0 < M := zero_lt_one.trans_le hM
  have h₁ : fluxSize W ≤ (4*M)⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : fluxSize W ≤ (36 * bulkConstant (2*M))⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  rw [← one_div,le_div_iff₀ (by positivity)] at h₁ h₂
  exact ⟨⟨lt_min W.threshold.1 (by positivity),min_le_left _ _⟩,by linarith,by linarith⟩

theorem commonSize_spec (hM : 1 ≤ M) (hη : 0 < ηh) : commonSize W ηh ∈ Ioc (0:ℝ) ηh ∧
    commonSize W ηh ≤ fluxSize W ∧ commonSize W ηh ≤ Family.Energy.threshold W.F.C' M ∧
      commonSize W ηh ≤ 1/W.F.C' :=
  ⟨⟨lt_min hη (lt_min (fluxSize_spec W hM).1.1 (lt_min (Family.Energy.choices hM _ 1).1.1
      (one_div_pos.mpr (zero_lt_one.trans_le W.F.C'_ge)))),min_le_left _ _⟩,
    (min_le_right _ _).trans (min_le_left _ _),
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _),
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)⟩

end Sizes

variable (E : ExtensionData) {cStar M ηh : ℝ}

/-- The preparation built from a registration witness and any signed
input at the common size. -/
def preparation (hc : cStar ∈ Ioc (0:ℝ) (1/2))
    (W : Family.Witness.{u,v,w,z,a,b} E.setup cStar E.Cext M)
    (A : NormalizedInput.{a,b} E.setup cStar E.Cext M (commonSize W ηh))
    (hη : 0 < ηh) (B : Terminal.Bounds.{a,b,z,z,v,w} A) : Preparation.{u,v,w,z,a,b} where
  extension := E
  cStar := cStar
  cap := hc
  M := M
  η := commonSize W ηh
  signed := A
  terminal := B
  windows := W
  higher := Prefix.Parameters.ofWitness W A B (fluxSize W) (fluxSize_spec W A.comparison).1
    (fluxSize_spec W A.comparison).2.1 (fluxSize_spec W A.comparison).2.2
    (commonSize_spec W A.comparison hη).2.1 (commonSize_spec W A.comparison hη).2.2.1
    (commonSize_spec W A.comparison hη).2.2.2

/-- The three functions of the comparison scales are strictly positive. -/
theorem scales_pos (P : Preparation.{u,v,w,z,a,b}) {K v₀ : ℝ} (hK : 0 ≤ K) (hv : 0 < v₀) :
    0 < Global.Scales.harmonic K hv ∧ 0 < P.S.r hK hv ∧ 0 < P.S.T hK hv :=
  ⟨Global.Scales.harmonic_pos K hv,P.S.r_pos hK hv,P.time_pos hK hv⟩

/-- One witness and one size serve every signed input with terminal
estimates at that size, in the low and in the higher estimates. -/
theorem registration (hc : cStar ∈ Ioc (0:ℝ) (1/2)) (hM : 1 ≤ M) (hη : ηh ∈ Ioc (0:ℝ) 1)
    (hA : ∀ e ∈ Ioc (0:ℝ) ηh, ∃ A : NormalizedInput.{a,b} E.setup cStar E.Cext M e,
      Nonempty (Terminal.Bounds.{a,b,z,z,v,w} A)) :
    ∃ (W : Family.Witness.{u,v,w,z,a,b} E.setup cStar E.Cext M) (η : ℝ), η ∈ Ioc (0:ℝ) ηh ∧
      (∃ P : Preparation.{u,v,w,z,a,b},
        P.extension = E ∧ P.cStar = cStar ∧ P.M = M ∧ P.η = η) ∧
      ∀ (A : NormalizedInput.{a,b} E.setup cStar E.Cext M η)
        (B : Terminal.Bounds.{a,b,z,z,v,w} A), ∃ H : Prefix.Parameters W A B,
        let P : Preparation.{u,v,w,z,a,b} := ⟨E,cStar,hc,M,η,A,B,W,H⟩
        P.S.signed = A.toSignedReference ∧ P.S.W = W ∧ P.higher.input = A ∧
          P.higher.bounds = B ∧ ∀ {K v₀ : ℝ} (hK : 0 ≤ K) (hv : 0 < v₀),
            0 < Global.Scales.harmonic K hv ∧ 0 < P.S.r hK hv ∧ 0 < P.S.T hK hv := by
  obtain ⟨W⟩ := Family.windows.{u,v,w,z,a,b} E.setup hc.1 E.one_le hM
  have hs := (commonSize_spec W hM hη.1).1
  obtain ⟨A,⟨B⟩⟩ := hA _ hs
  exact ⟨W,commonSize W ηh,hs,⟨preparation E hc W A hη.1 B,rfl,rfl,rfl,rfl⟩,fun A B =>
    ⟨(preparation E hc W A hη.1 B).higher,rfl,rfl,rfl,rfl,
      fun hK hv => scales_pos (preparation E hc W A hη.1 B) hK hv⟩⟩

end Curvature.Final
