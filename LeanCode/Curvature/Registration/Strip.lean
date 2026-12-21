import Curvature.Registration.Strip.Transport
import Curvature.Registration.TerminalMargin

/-!
# A registered strip with its two transported patches

Lemma 125.11 (`st:fd188-1:strip`). Use the preselected signed
reference, with the same extension in both signs. The comparison
parameter is 2M, the physical size is η, and the reference size is
6η. No new choice of slab, phase, spatial chart or cap is made.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Extension.Classical (Choices Setup ReferenceData)
variable {K v₀ η : ℝ} {W : StripWindow K v₀} {p : FamilyParameters}
    {c : Choices} {s : Setup c} {D : ReferenceData s}
    {q : W.Original W.b} {y : OpenPartialHomeomorph (W.Original W.b) X}

theorem StripPatch.registered {B : SignedWitness true p.M η} {ψ : StripCap W B.R}
    (H : StripPatch W p B.R q ψ)
    (hc : ∀ x ∈ closedBall (0:X) (p.R₀+p.θ), B.R.ι x ∈ ψ.target)
    (hη : η ∈ Ioc (0:ℝ) p.ηg) (hd : W.d ≤ p.c)
    (hW : W.ShiftedBounds η) (hD : B.For D) :
    Nonempty (StripData W p D B q ψ) := by
  obtain ⟨hl,hu,_⟩ := p.terminal_bounds W.d_pos hη.1 hd hη.2
  obtain ⟨L⟩ := (H.matched hη.1 hW hc).terminal_margin rfl hl hu
  let Z : StripPlacement W p B q ψ := ⟨hη,hd,H,hW,hc,L⟩
  exact ⟨Z.toStrip hD⟩

theorem registered_strip (p : FamilyParameters) (B : SignedPair p.M η)
    (hD : B.plus.For D ∧ B.minus.For D)
    (hη : η ∈ Ioc (0:ℝ) p.ηg) (hd : W.d ≤ p.c) (hW : W.ShiftedBounds η)
    (H : StripChart W B.minus.R q y) :
    Nonempty (StripData W p D B.minus q (quarter W B.minus.R y)) :=
  (H.patch p).registered (H.match_cover p) hη hd hW hD.2

end Curvature.Registration
