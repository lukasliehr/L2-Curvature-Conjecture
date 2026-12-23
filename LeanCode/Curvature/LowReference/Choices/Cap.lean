import Curvature.LowReference.Choices.Guarantees
import Curvature.LowReference.Development.Basic
import Curvature.NormalRecord.Choices
import Curvature.Optical.InitialCap.Cauchy
import Curvature.Strategy.Provisional.AngularCharts
import Curvature.Terminal.PreparedInput

/-!
# Cap and low constants

Definition `st:fd180-5:choices`, item 1. The structure `CapChoices` holds the witnesses and numbers
in the order of the text, and `CapChoices.Admissible` the conditions on them. The common preparation
of `st:fd152-1:cap-preparation` with one inverse pair, the profile `ψ` and the constants of
`st:a20-reference-unit:exterior` are the low choices of the normal record. The prepared input of
`st:fm198-2:prepared` is taken on the same preparation, so that both have one seed, one strip
improvement witness and `ε_g = ε₁`. On `[0,ε_sel]` the seed is the one of the selected inverse, and
it agrees with the cutoff of every incoming chart by `st:a16-optical-cap:cauchy`.
-/

open Set
noncomputable section

namespace Curvature.NormalRecord

open Angular (Sphere)
open Extension.Classical.Final (extensionConstant)
open Initial.Annulus (CutoffInput Parameters)
open Initial.StripSelection (Frame)
open LowReference.Selected (BufferNumbers)
open Optical.Lapse (prefixParameters)
open ProductSlab.FixedPhase (Partition)
open Strategy.Provisional (AngularWitness Choices)
open Terminal (InputChoices ThresholdWitness)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- Item 1 of `st:fd180-5:choices`. `low` consists of the common preparation with the inverse pair
`(C_sel,ε_sel)`, the profile `ψ`, the exterior witnesses `(C_L,K_out,R_b,R_p,…)` and the numbers
`K₀`, `C_data`, `C_I`, `C_prep`. `thresholds` completes it to a prepared input on the same seed,
`buffer` holds `d_buf`, `C_buf`, and `(ε_A,C_A')` is the pair of the angular cap bounds. The numbers
`d_ext`, `m_ext` belong to the exterior witnesses. -/
structure CapChoices (p : Parameters A) where
  low : Low p
  thresholds : ThresholdWitness low.choices.seed
  buffer : BufferNumbers
  εA : ℝ
  CA : ℝ
  dext : ℝ
  mext : ℝ

namespace CapChoices

/-- The conditions of item 1. The bounds `C_data ≥ 1`, `d_buf > 0` and `C_buf ≥ 1` belong to `low`
and `buffer`, and the exterior witnesses carry their conclusion in `low.guarantee`. -/
structure Admissible (P : CapChoices p) : Prop where
  /-- `ε_A ∈ (0,ε_g]` and `C_A' > 0` are witnesses of `st:fd152-1:cap-angular`. -/
  angular : AngularWitness P.low.choices.toPreparation P.εA P.CA
  /-- The frame constant of (S5) is `C_I = C_buf`. -/
  frame : P.low.CI = P.buffer.Cbuf
  /-- `C_prep ≥ max(2,2C_buf)`. -/
  prep : max 2 (2 * P.buffer.Cbuf) ≤ P.low.Cprep
  /-- `K₀ ≥ max(1,C_ext,K_out)`. -/
  reference : max 1 (max (extensionConstant A.C_low) P.low.exterior.K) ≤ P.low.K₀
  dext_mem : P.dext ∈ Ioc (0:ℝ) 1
  mext_mem : P.mext ∈ Ioc (0:ℝ) 1
  /-- `(d_ext,m_ext)` are witnesses of `st:fd152-4:reference-exterior` at the exterior witnesses. -/
  exterior : ExteriorGuarantee.{u} P.low.exterior P.dext P.mext

variable (P : CapChoices p)

/-- The prepared input on the same preparation, with its geometry exponent. -/
def input : InputChoices p := .ofPreparation P.low.choices.toPreparation P.thresholds

/-- `ε₀ = min(ε_A,ε_sel)`. -/
def ε₀ : ℝ := min P.εA P.low.choices.inverse.ε

/-- `C_cap = max(1,C_A')`. -/
def Ccap : ℝ := max 1 P.CA

theorem one_le_Ccap : 1 ≤ P.Ccap := le_max_left _ _

/-- The prepared input and the low choices have the same seed, exponent and graph threshold, and
`ε_g = ε₁ = min(ε_L,1,ε_*/(3C_p))` with `C_p = C₀^strip`. -/
theorem input_threshold : P.input.seed = P.low.choices.seed ∧ P.input.β = P.low.choices.β ∧
    P.low.choices.β ∈ Ioo (0:ℝ) (1/2) ∧ P.low.choices.threshold = P.input.ε₁ ∧
    P.input.ε₁ = min P.low.choices.seed.strip.εL
      (min 1 (Parabolic.Continuation.Threshold.ε / (3 * P.low.choices.seed.strip.Cp))) :=
  ⟨rfl,rfl,P.low.choices.range,rfl,P.input.ε₁_eq⟩

/-- `C_p ≥ √2 C_data^aux`, and `(D₀,C_L,C_G,ε_L)` is one improvement witness at `C_p`. -/
theorem strip : √2 * P.low.choices.seed.strip.Cdata ≤ P.low.choices.seed.strip.Cp ∧
    Initial.Improvement.Witness p P.low.choices.seed.strip.Cp P.low.choices.seed.strip.D₀
      P.low.choices.seed.strip.CL P.low.choices.seed.strip.CG P.low.choices.seed.strip.εL :=
  ⟨P.input.constants.2.1.1,P.input.constants.2.2.1⟩

/-- The scalar, vector, covector, endomorphism and covariant two-tensor types belong to the fixed
angular collection. The strip profile has order 64 and the heat profile of the scalar and screen
resolutions has order at least two. -/
theorem profiles : ({(0,0),(1,0),(0,1),(1,1),(0,2)} : Finset (ℕ × ℕ)) ⊆
      P.low.choices.types.members ∧
    P.low.choices.seed.strip.dyadic.profiles.N = 64 ∧ 2 ≤ P.low.choices.seed.heat.N :=
  ⟨P.low.choices.tensors.1,P.low.choices.profiles.1,P.low.choices.profiles.2.2.1⟩

/-- The normal prefix parameters `(Λ_E,K_e,2,α,(J_j))` of the exterior witnesses, with
`Λ_E = 2e²`, and the two radii `R_b`, `R_p` with `8 ≤ R_b` and `2R_b ≤ R_p`. -/
theorem exterior_parameters : (prefixParameters A).Λ = 2 * Real.exp 2 ∧
    (prefixParameters A).slow = 2 ∧ (prefixParameters A).α = c.α ∧ 8 ≤ P.low.radius ∧
      2 * P.low.radius ≤ Exterior.radius P.low.exterior.jp :=
  ⟨rfl,rfl,rfl,P.low.radius_le.1,P.low.radius_le.2.1⟩

/-- `0 < ε_prep ≤ η₁`. -/
theorem εprep_mem : P.input.εprep ∈ Ioc (0:ℝ) p.η₁ := ⟨P.input.εprep_pos,P.input.εprep_le.1⟩

/-- Agreement of the seeds, by `st:a16-optical-cap:cauchy`. For an input of size at most `ε_g`
the cutoff with φ of every incoming chart for its normalized auxiliary pair is the seed U of the
preparation, for every certificate and every horizontal basis. At size zero U is affine, and the
ordered phases are `-U(x,-ω)` and `U(x,ω)`. When the size is at most `ε_sel`, the selected inverse
holds for this seed on the full range of the pair `(C_sel,ε_sel)`. -/
theorem seed_agreement (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.low.choices.threshold)
    (B : Frame) :
    (type_of% (Optical.InitialCap.cauchy P.low.choices.seed D hs B)) ∧
      P.low.choices.U D hs = P.low.choices.seed.U D hs B ∧
      (D.d.η.toReal ≤ P.low.choices.inverse.ε →
        Initial.SelectedInverse.Result D.h D.g (P.low.choices.U D hs)) :=
  ⟨Optical.InitialCap.cauchy _ D hs B,P.low.choices.U_eq D hs B,
    fun h => P.low.choices.inverse.inverse D h⟩

namespace Admissible

variable {P} (h : P.Admissible.{u})
include h

theorem one_le_K₀ : 1 ≤ P.low.K₀ := (le_max_left _ _).trans h.reference

theorem extension_le : extensionConstant A.C_low ≤ P.low.K₀ :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans h.reference

theorem exterior_le : P.low.exterior.K ≤ P.low.K₀ :=
  ((le_max_right _ _).trans (le_max_right _ _)).trans h.reference

theorem two_le : 2 ≤ P.low.Cprep := (le_max_left _ _).trans h.prep

/-- `2C_I ≤ C_prep`. -/
theorem frame_le : 2 * P.low.CI ≤ P.low.Cprep :=
  (congrArg (2 * ·) h.frame).trans_le ((le_max_right _ _).trans h.prep)

theorem ε₀_pos : 0 < P.ε₀ := lt_min h.angular.range.1 P.low.choices.inverse.range.1

/-- `ε₀ ≤ min(ε_sel,ε_g)`. -/
theorem ε₀_le : P.ε₀ ≤ min P.low.choices.inverse.ε P.low.choices.threshold :=
  le_min (min_le_right _ _) ((min_le_left _ _).trans h.angular.range.2)

end Admissible

/-- Item 1 can be satisfied for every common preparation, every profile ψ, all `d_buf`, `C_buf`,
every `C_prep ≥ max(2,2C_buf)` and `C_data ≥ 1`, with `K₀` above any given number. -/
theorem exists_admissible (Q : Choices p) (ψ : Partition) (N : BufferNumbers) {Cprep Cdata : ℝ}
    (hp : max 2 (2 * N.Cbuf) ≤ Cprep) (hd : 1 ≤ Cdata) (B : ℝ) : ∃ P : CapChoices p,
      P.low.choices = Q ∧ P.low.profile = ψ ∧ P.buffer = N ∧ P.low.Cprep = Cprep ∧
        P.low.Cdata = Cdata ∧ B ≤ P.low.K₀ ∧ P.Admissible.{u} := by
  obtain ⟨k,hk⟩ := Optical.Lapse.reference_exterior A
  obtain ⟨W⟩ := Terminal.exists_thresholds Q.seed
  obtain ⟨εA,CA,hA⟩ := Strategy.Provisional.exists_angularWitness Q.toPreparation
  obtain ⟨d,hd',m,hm,H⟩ := exists_exterior.{u} k hk
  let K₀ := max (max 1 (max (extensionConstant A.C_low) k.K)) B
  let L : Low p := ⟨Q,ψ,k,hk,K₀,Cdata,N.Cbuf,Cprep,(le_max_left _ _).trans (le_max_left _ _),hd,
    N.one_le,(le_max_left _ _).trans hp⟩
  exact ⟨⟨L,W,N,εA,CA,d,m⟩,rfl,rfl,rfl,rfl,rfl,le_max_right _ _,
    ⟨hA,rfl,hp,le_max_left _ _,hd',hm,H⟩⟩

end CapChoices
end Curvature.NormalRecord
