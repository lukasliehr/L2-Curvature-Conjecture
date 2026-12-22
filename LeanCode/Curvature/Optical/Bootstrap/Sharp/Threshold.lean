import Curvature.Optical.Bootstrap.Sharp.Positive
import Curvature.Optical.Bootstrap.Sharp.Degenerate

/-!
# One set of choices for all prefix lengths

For `st:a16-sharp:main` use the actual branch at the given sign,
direction and real level. The zero-duration branch only uses the
cap data. Positive duration at size zero uses the prescribed frame
with the promoted size bound.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.SharpEstimate

open Sharp (X Cutoff slab Q)
open Sharp.Frame (ListSpace)
open Resolvent (gradientWords gradientEnergy)
open Sobolev (Gradient L2Class Hs)
open Heat (Profiles)
open Heat.Parameter (Time)
open Massive.EnergyProduct (restrict)
open Angular (Sphere Space)
open Angular.Frequency (Sign)
open Joint (Grad)

variable {C : Cutoff} {p : Profiles} {K₀ h η s B L : ℝ} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

def select (P : Prefix C p K₀ h η s) (hs : 0 < s) (he : 0 < η)
    (σ : Sign) (w₀ : Sphere) (z : ℝ) (hl : h + η ≤ threshold K₀) :
    SmallFace C p K₀ h η s :=
  ⟨⟨P,hs,he,σ,w₀,z⟩,hl⟩

theorem select_branch (P : Prefix C p K₀ h η s) (hs : 0 < s) (he : 0 < η)
    (σ : Sign) (w₀ : Sphere) (z : ℝ) (hl : h + η ≤ threshold K₀) :
    (select P hs he σ w₀ z hl).B = (P.positive hs).branch σ w₀ ∧
    (select P hs he σ w₀ z hl).z = z ∧
    ∀ q, σ.val * (select P hs he σ w₀ z hl).B.u q = (select P hs he σ w₀ z hl).setting.d.U q :=
  ⟨rfl,rfl,(select P hs he σ w₀ z hl).B.signed⟩

/-- The two constants and the threshold are uniform over all faces.
The bound at the singleton and at size zero has the explicit factor
K₀ to the power 3/2, included in the common upper bound. -/
structure Choices (C : Cutoff) (p : Profiles) (K₀ δ B : ℝ) : Prop where
  range : δ ∈ Ioc 0 1
  small : δ + δ ≤ threshold K₀
  degenerate : K₀ ^ ((3:ℝ)/2) ≤ B
  positive : 0 < B
  cap : ∀ {h η : ℝ} (P : Prefix C p K₀ h η 0) (σ : Sign) (w₀ : Sphere) (z : ℝ),
    ZeroTime P σ w₀ z
  zero : ∀ {h s : ℝ} (P : Prefix C p K₀ h 0 s) (hs : 0 < s) (σ : Sign) (w₀ : Sphere) (z : ℝ),
    ZeroSize P hs σ w₀ z
  faces : PositiveFaces C p K₀ δ B

theorem choices (C : Cutoff) (p : Profiles) (hk : 1 ≤ K₀) :
    ∃ δ B, Choices C p K₀ δ B := by
  obtain ⟨δ,K,hr,hl,hb,hp,hf⟩ := positive_faces C p hk
  exact ⟨δ,K,hr,hl,hb,hp,fun P σ w z => zero_time P σ w z,
    fun P hs σ w z => zero_size P hs σ w z,hf⟩

end Curvature.Optical.Bootstrap.SharpEstimate
