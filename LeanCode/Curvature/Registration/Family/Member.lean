import Curvature.Registration.Family.Cap
import Curvature.Registration.Family.Geometry.Region

/-!
# The physical and signed data of an individual family member

Definition 125.5 (`st:fm188-1:family`). The member retains the supplied
signed input, so that its phases, reference development and cap
identification are those of the selected extension. All three patch
families are on the original full fibres. The index type is arbitrary.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family

open Harmonic (X)
open Extension.Classical (Choices Setup)
open TerminalCover (patch Multiplicity)

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ}
    (W : StripWindow K v₀) (F : FamilyConstants) (A : SignedReference s cStar Cext M η)

set_option maxHeartbeats 800000 in
structure Base where
  q : W.Original W.b
  y : ChartAt W
  cap : Cap W A q y
  G : FamilyGeometry W F cap.R cap.ψ
  size : F.C' * η ∈ Ioc (0:ℝ) 1
  fields : Fields cap.B F.C'

variable {W F A}

namespace Base
variable (I : Base W F A)

def large := patch I.y 4
def preserved := patch I.y 1

theorem inner_eq : I.G.inner = patch I.y (4*F.Rin) :=
  I.cap.patch_eq ((mul_lt_mul_of_pos_left (F.inner.trans F.R₁_lt) (by norm_num : (0:ℝ) < 4)).le.trans
    F.preserved.le)

theorem outer_eq : I.G.outer = patch I.y (4*F.R₂) :=
  I.cap.patch_eq F.preserved.le

theorem U_eq : I.G.U = W.transport W.a W.b ⁻¹' patch I.y (4*F.R₂) :=
  congrArg ((W.transport W.a W.b) ⁻¹' ·) I.outer_eq

theorem preserved_eq : I.preserved = I.cap.ψ.source := I.cap.source.symm

theorem open_patch (r : ℝ) : IsOpen (patch I.y r) :=
  I.y.continuousOn.isOpen_inter_preimage I.y.open_source isOpen_ball

theorem open_inner : IsOpen I.G.inner := I.inner_eq.symm ▸ I.open_patch _
theorem open_outer : IsOpen I.G.outer := I.outer_eq.symm ▸ I.open_patch _
theorem open_U : IsOpen I.G.U := I.open_outer.preimage (W.transport W.a W.b).continuous

theorem patch_nesting : I.G.inner ⊆ I.G.outer ∧ I.G.outer ⊆ I.preserved ∧ I.preserved ⊆ I.large := by
  rw [I.inner_eq,I.outer_eq]
  exact ⟨TerminalCover.patch_mono (by linarith [F.inner,F.R₁_lt]),
    TerminalCover.patch_mono F.preserved.le,TerminalCover.patch_mono (by norm_num)⟩

theorem center : I.q ∈ I.G.inner := by
  rw [I.inner_eq]
  exact ⟨I.cap.matching.center,by
    rw [mem_preimage,I.cap.matching.origin]
    exact mem_ball_self (mul_pos (by norm_num) F.pos)⟩

end Base

/-- All members refer to a single physical window and a single signed
input. Each multiplicity uses its own original fibre. -/
structure Overlap {ι : Type*} (I : ι → Base W F A) : Prop where
  countable : Countable ι
  covers : ∀ x : W.Original W.b, ∃ i, x ∈ (I i).G.inner
  outer : Multiplicity F.N (fun i => (I i).G.outer)
  large : Multiplicity F.N (fun i => (I i).large)
  transported : Multiplicity F.N (fun i => (I i).G.U)

namespace Overlap

variable {ι : Type*} {I : ι → Base W F A} (h : Overlap I)
include h

theorem centers : (range fun i => (I i).q).Countable := by
  letI := h.countable
  exact countable_range _

theorem graphs : Multiplicity F.N (fun i => (I i).G.pa '' ball 0 F.RU) ∧
    Multiplicity F.N (fun i => (I i).G.pa '' ball 0 F.RV) :=
  ⟨h.transported.mono fun i => (I i).G.graphs.2.2.1,
   h.transported.mono fun i => (I i).G.graphs.2.2.2⟩

end Overlap
end Curvature.Registration.Family
