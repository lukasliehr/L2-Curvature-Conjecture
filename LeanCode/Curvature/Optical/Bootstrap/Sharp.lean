import Curvature.Optical.Bootstrap.Sharp.Threshold
import Curvature.Optical.Bootstrap.Sharp.Comparison
import Curvature.Optical.PreparedInitial.Seed

/-!
# Sharp optical estimates on a broad right prefix

Theorem `st:a16-sharp:main`. One choice of both small parameters
covers every duration, sign, direction and level. The zero cases
carry the original cap data. On a positive face the physical tensor
representatives use the same time derivative and initial trace as
the parallel lists.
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

def Full (A : SmallFace C p K₀ h η s) (B : ℝ) : Prop :=
  ∃ Pχ Gχ Pζ Gζ, FaceBounds A B Pχ Gχ Pζ Gζ ∧
    Agreement A (A.setting.list A.setting.χ) Pχ Gχ ∧
    Agreement A (A.setting.list A.setting.zeta) Pζ Gζ

theorem full_of_bounds {Pχ Gχ Pζ Gζ} (H : FaceBounds A B Pχ Gχ Pζ Gζ) :
    Full A B :=
  ⟨Pχ,Gχ,Pζ,Gζ,H,comparison A H.chi (H.chi_bound.trans_lt ENNReal.ofReal_lt_top),
    comparison A H.zeta (H.zeta_bound.trans_lt ENNReal.ofReal_lt_top)⟩

/-- At zero duration the cap is specified independently of a time
extension. At zero size and positive duration use the promoted
selection with its original branch. -/
structure Conclusion (C : Cutoff) (p : Profiles) (K₀ h₀ η₀ B : ℝ) : Prop where
  ray : h₀ ∈ Ioc 0 1
  data : η₀ ∈ Ioc 0 1
  bound : 0 < B
  cap_bound : K₀ ^ ((3:ℝ)/2) ≤ B
  cap : ∀ {h η : ℝ} (P : Prefix C p K₀ h η 0) (σ : Sign) (w₀ : Sphere) (z : ℝ),
    ZeroTime P σ w₀ z
  zero : ∀ {h s : ℝ} (P : Prefix C p K₀ h 0 s) (hs : 0 < s) (σ : Sign) (w₀ : Sphere) (z : ℝ),
    ZeroSize P hs σ w₀ z
  positive : ∀ {h η s : ℝ} (P : Prefix C p K₀ h η s), h ≤ h₀ → η ≤ η₀ →
    ∀ (hs : 0 < s) (he : 0 < η) (σ : Sign) (w₀ : Sphere) (z : ℝ),
      ∃ hl : h + η ≤ threshold K₀, Full (select P hs he σ w₀ z hl) B

theorem sharp (C : Cutoff) (p : Profiles) (hk : 1 ≤ K₀) :
    ∃ h₀ η₀ B : ℝ, Conclusion C p K₀ h₀ η₀ B := by
  obtain ⟨δ,K,H⟩ := choices C p hk
  refine ⟨δ,δ,K,H.range,H.range,H.positive,H.degenerate,H.cap,H.zero,?_⟩
  intro h η s P hh hη hs he σ w₀ z
  have hl := (add_le_add hh hη).trans H.small
  obtain ⟨_,_,_,_,hb⟩ := H.faces (select P hs he σ w₀ z hl) hh hη
  exact ⟨hl,full_of_bounds _ hb⟩

/-- The seed may be fixed first. The proof uses the graph and flux
hypotheses of the prefix directly, so it imposes no extra restriction
by the strip threshold on the prefix size. -/
theorem prepared {c : Extension.Classical.Choices} {U : Extension.Classical.Setup c}
    {d : Initial.Annulus.Parameters U} (P : PreparedInitial.Seed.Choices d) (hk : 1 ≤ K₀) :
    ∃ h₀ η₀ B : ℝ, Conclusion P.fourier P.heat K₀ h₀ η₀ B :=
  sharp _ _ hk

end Curvature.Optical.Bootstrap.SharpEstimate
