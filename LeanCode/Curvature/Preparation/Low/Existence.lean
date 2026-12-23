import Curvature.Final.EllipticTolerances
import Curvature.Preparation.Low.Radial
import Curvature.Preparation.Parameters

/-!
# Existence of the bounds preceding the angular scale

Lemma `st:ff208-1:low`. Every initial tuple `I` has parameters `P(1)` with `Λ_g = 2e²` and
`C_prep = max(2,2C_buf)`. The order of the choices is that of the text: the buffer witnesses, the
exterior witnesses with the radial choices, `K₀ = max(2,C_ext⁰,C,K,C_buf)` and
`C_data^unit = max(K₀,C_data)`, the angular cap bounds, `d_ext` and `m_ext`, the qualitative
threshold, the full optical witnesses at these constants, the critical lapse at `(K₀,R_b)`, the
Hessian family with its tolerances, and at last the minima `d_low` and `η_low`. The multipliers,
the datum and its size do not occur.
-/

open Set
noncomputable section

namespace Curvature.Preparation

open Extension.Classical.Final (extensionConstant)
open NormalRecord (CapChoices Low OpticalNumbers exists_exterior exists_qualitative
  radialPartition)
open Optical.Lapse (prefixRatio)
open Strategy.PrefixWaves (exists_optical)

universe u

/-- **Lemma** `st:ff208-1:low`. The fixed parameters `P(1)` exist over every initial tuple `I`, with
`Λ_g = 2e²` and `C_prep = max(2,2C_buf)`. -/
theorem exists_lowParameters (I : InitialParameters) : ∃ P : LowParameters.{u} I,
    P.base.Λ = prefixRatio ∧
      P.common.low.Cprep = max 2 (2 * P.common.cap.buffer.Cbuf) := by
  obtain ⟨N,hN⟩ := Terminal.ReferenceBuffer.reference_buffer
  obtain ⟨k,hk,Q,-,-⟩ := exterior_radius I.choices.seed I.choices.range
  obtain ⟨εA,CA,hA⟩ := Strategy.Provisional.exists_angularWitness I.choices.toPreparation
  obtain ⟨dext,hd,mext,hm,hE⟩ := exists_exterior.{u} k hk
  let K₀ : ℝ := max 2 (max (extensionConstant I.setup.C_low) (max k.C (max k.K N.Cbuf)))
  have hK₀ : 1 ≤ K₀ := one_le_two.trans (le_max_left _ _)
  have hx : extensionConstant I.setup.C_low ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hk₀ : k.K ≤ K₀ := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  let L : Low I.annulus := ⟨I.choices,radialPartition I.choices.spectral,k,hk,K₀,
    max K₀ I.choices.seed.strip.Cdata,N.Cbuf,max 2 (2 * N.Cbuf),hK₀,hK₀.trans (le_max_left _ _),
    N.one_le,le_max_left _ _⟩
  let W : CapChoices I.annulus := ⟨L,I.thresholds,N,εA,CA,dext,mext⟩
  have hW : W.Admissible.{u} := ⟨hA,rfl,le_rfl,max_le hK₀ (max_le hx hk₀),hd,hm,hE⟩
  obtain ⟨aq,haq,-,hq⟩ := exists_qualitative.{u} I.choices
  obtain ⟨w,af,f,hw,ho⟩ := exists_optical hW
  obtain ⟨Y⟩ := exists_lapseWitness hK₀ k.jb
  obtain ⟨V,γ,β,-,-,-,hT,hl⟩ := Final.elliptic_tolerances
  let O : OpticalNumbers := w.numbers af f
  have hO : O.Admissible.{u} W aq := ho aq
  have hr : 0 < O.η / O.K := div_pos hO.weight.1 (one_pos.trans_le hO.one_le_K)
  let d : ℝ := min (min 1 O.dopt) (min k.d₀ (min dext Y.d₀))
  let η : ℝ := min (min 1 (min O.ηopt (min (O.η / O.K) O.η))) (min k.m₀ (min mext Y.m₀))
  have hd₀ : 0 < d := lt_min (lt_min one_pos hO.dopt_pos)
    (lt_min k.distortion.1 (lt_min hd.1 Y.positive.1))
  have hη : 0 < η := lt_min (lt_min one_pos (lt_min hO.ηopt_pos (lt_min hr hO.weight.1)))
    (lt_min k.thresholds.1 (lt_min hm.1 Y.positive.2.1))
  have hp : η ≤ Q.ext.ηE := ((min_le_right _ _).trans (min_le_left _ _)).trans
    (k.thresholds.2.1.trans_eq Q.phase.2.1.symm)
  exact ⟨{
    common := ⟨W,O,⟨aq,d,η⟩⟩
    prepared := ⟨hW,hO,⟨haq,hq,hd₀,min_le_left _ _,hη,min_le_left _ _⟩⟩
    choices_eq := rfl
    input_eq := rfl
    initial := hN _
    optical := w
    guarantee := hw
    same := sameWitnesses_numbers w af f
    family := V
    γ := γ
    β := β
    tolerances := ⟨hT,hl⟩
    lapse := Y
    distortion_le := min_le_right _ _
    size_le := min_le_right _ _
    base := RadialChoices.base (L := L) Q I.heat ⟨hd₀,hη,hη⟩
    low_eq := rfl
    thresholds_eq := ⟨rfl,rfl,rfl⟩
    exterior_le := hp
    seed := Q.seed
    Bq := Q.Bq
    one_le_Bq := Q.one_le_Bq
    outer := Q.outer },rfl,rfl⟩

end Curvature.Preparation
