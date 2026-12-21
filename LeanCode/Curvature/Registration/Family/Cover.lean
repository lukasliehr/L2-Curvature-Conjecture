import Curvature.Registration.Family.Member
import Curvature.Registration.Family.Select
import Curvature.Registration.Family.Geometry.Induced

/-!
# Choosing the registered centres

Theorem 125.13 (`st:a2-registered-family:windows`). The cover is
chosen after fixing the chart at every centre. Restrict all data to
the selected index set. Use the same multiplicity bound on the large
patches, on the outer patches and on their inverse images at time a.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family

open Harmonic (X)
open Extension.Classical (Choices Setup ReferenceData)
open Terminal.Cap (Patch)
open TerminalCover (patch Multiplicity)

variable {c : Choices} {s : Setup c} {cStar Cext η K v₀ : ℝ} {p : FamilyParameters}
    {W : StripWindow K v₀} (A : SignedReference s cStar Cext p.M η)
    {q : W.Original W.b} {y : ChartAt W} {Z : ReferenceData s}

def accept (hη : η ≤ p.threshold) (hd : W.d ≤ p.c)
    (hr : W.r ≤ physicalRadius K W.window.curvature.positive η)
    (H : Patch s cStar η (W.dev.datum W.b) q W.harmonicScale y Z) : Base W p.constants A :=
  let L := select A hr H
  { q := q
    y := y
    cap := L
    G := (Classical.choice (L.strip hη hd hr)).familyGeometry (TerminalCover.N p)
    size := (p.sizes ⟨A.size.1,hη⟩).2
    fields := fields L.B p.one_le A.size }

theorem cover (hη : η ≤ p.threshold) (hd : W.d ≤ p.c)
    (hr : W.r ≤ physicalRadius K W.window.curvature.positive η)
    (hc : ∀ q : W.Original W.b, ∃ (y : ChartAt W) (Z : ReferenceData s),
      Patch s cStar η (W.dev.datum W.b) q W.harmonicScale y Z) :
    ∃ (Q : Set (W.Original W.b)) (I : Q → Base W p.constants A),
      Overlap I ∧ ∀ i, (I i).q = i.val := by
  choose y Z H using hc
  obtain ⟨Q,hQ⟩ := TerminalCover.exists_cover (M := (W.dev.datum W.b).M)
    (hg := (W.dev.datum W.b).metric) p y W.harmonicScale_pos (fun q => (H q).chart)
  let I : Q → Base W p.constants A := fun i => accept A hη hd hr (H i.val)
  have he : (fun i => (I i).G.outer) = (fun i : Q => patch (y i.val) (4*p.R₂)) :=
    funext fun i => (I i).outer_eq
  have ho : Multiplicity p.constants.N (fun i => (I i).G.outer) := he.symm ▸ hQ.outer
  refine ⟨Q,I,⟨hQ.countable,?_,ho,hQ.large,ho.preimage (W.transport W.a W.b)⟩,fun i => rfl⟩
  intro x
  obtain ⟨i,hi⟩ := hQ.inner x
  exact ⟨i,(I i).inner_eq.symm ▸ hi⟩

end Curvature.Registration.Family
