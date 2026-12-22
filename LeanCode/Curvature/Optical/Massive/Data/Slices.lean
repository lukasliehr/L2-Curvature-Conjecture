import Curvature.Optical.Massive.Data.List
import Curvature.Optical.Massive.Multiplier.Measurable
import Curvature.Optical.Massive.Leaf
import Curvature.Heat.WeakGradient.Measure

/-!
# Specified classes, area and Fourier norms

For `st:ff110-1:data` all mixed norms are extended. The admissibility
test checks joint measurability and either almost every spatial slice
or every specified spatial slice. In a projected bundle these tests
apply to the included tensor list. No measurability in time of the
projection itself is required.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X Cutoff)
open Sharp.Frame (Leaf ListSpace)
open Sobolev (L2Class)
open Heat.Parameter (Time completed)
open Hodge (intervalMeasure)
open Fourier.ProductL2 (slice slice_of_ae coe_slice slice_zero)

variable {s C₀ h η : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : Time s × X → E} {u : Time s → L2Class 2 E} {q : Mode}

/-- Slice quantifier for the given time norm. -/
def Required (q : Mode) (P : Time s → Prop) : Prop :=
  match q with
  | .two => ∀ᵐ t ∂intervalMeasure s, P t
  | .sup => ∀ t, P t

theorem Required.mono {P Q : Time s → Prop} (hp : Required q P)
    (h : ∀ t, P t → Q t) : Required q Q := by
  cases q with
  | two => exact Filter.Eventually.mono hp h
  | sup => exact fun t => h t (hp t)

theorem required_iff {P Q : Time s → Prop} (h : ∀ t, P t ↔ Q t) :
    Required q P ↔ Required q Q :=
  ⟨fun hp => hp.mono (fun t => (h t).mp),fun hq => hq.mono (fun t => (h t).mpr)⟩

theorem admissible_iff :
    Admissible q f u ↔ AEStronglyMeasurable f ((intervalMeasure s).prod volume) ∧
      Required q (fun t => ⇑(u t) =ᵐ[volume] fun x => f (t,x)) := by
  cases q with
  | two => exact ⟨fun hu => ⟨hu.joint,hu.two rfl⟩,fun h => ⟨h.1,fun _ => h.2,by simp⟩⟩
  | sup => exact ⟨fun hu => ⟨hu.joint,hu.sup rfl⟩,fun h => ⟨h.1,by simp,fun _ => h.2⟩⟩

theorem Admissible.required (hu : Admissible q f u) :
    Required q (fun t => MemLp (fun x => f (t,x)) 2 volume) :=
  (admissible_iff.mp hu).2.mono fun t he => (Lp.memLp (u t)).ae_eq he

theorem admissible_slice :
    Admissible q f (slice volume f) ↔ AEStronglyMeasurable f ((intervalMeasure s).prod volume) ∧
      Required q (fun t => MemLp (fun x => f (t,x)) 2 volume) :=
  ⟨fun hu => ⟨hu.joint,hu.required⟩,fun h => admissible_iff.mpr ⟨h.1,
    h.2.mono fun _ ht => coe_slice ht⟩⟩

theorem Admissible.canonical (hu : Admissible q f u) : Admissible q f (slice volume f) :=
  admissible_slice.mpr ⟨hu.joint,hu.required⟩

theorem Admissible.area (hu : Admissible q f u) (F : Family C₀ h η s) :
    Required q (fun t => MemLp (fun x => f (t,x)) 2 (F.slice t).area) :=
  hu.required.mono fun t ht => ((F.slice t).leaf.P.memLp_iff).mpr ht

theorem area_admissible (F : Family C₀ h η s) :
    Admissible q f (slice volume f) ↔ AEStronglyMeasurable f ((intervalMeasure s).prod volume) ∧
      Required q (fun t => MemLp (fun x => f (t,x)) 2 (F.slice t).area) :=
  ⟨fun h => ⟨h.joint,h.area F⟩,fun h => admissible_slice.mpr ⟨h.1,
    h.2.mono fun t ht => ((F.slice t).leaf.P.memLp_iff).mp ht⟩⟩

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C : Cutoff)

open scoped Classical in
def Xq (q : Mode) (f : Time s × X → E) : ℝ≥0∞ :=
  if Admissible q f (slice volume f) then realX C q (slice volume f) else ⊤

theorem realX_congr {v : Time s → L2Class 2 E}
    (huv : u =ᵐ[intervalMeasure s] v) : realX C .two u = realX C .two v :=
  tsum_congr fun j => eLpNorm_congr_ae (huv.mono fun _ ht =>
    congrArg (fun w : L2Class 2 E => ‖Sharp.realProject C j w‖ₑ) ht)

theorem Xq_eq (hu : Admissible q f u) : Xq C q f = realX C q u := by
  rw [Xq,if_pos hu.canonical]
  cases q with
  | two => exact realX_congr C (hu.version EventuallyEq.rfl).symm
  | sup => rw [funext hu.slice_eq]

theorem Xq_admissible (hf : Xq C q f ≠ ⊤) : Admissible q f (slice volume f) := by
  by_contra hc
  exact hf (if_neg hc)

/-- The bulk sum may always be computed on joint Borel data with
the exceptional spatial classes set to zero. -/
theorem Xq_borel (hu : Admissible .two f u) :
    ∃ G : Time s × X → E, StronglyMeasurable G ∧
      f =ᵐ[(intervalMeasure s).prod volume] G ∧
      (∀ t, ¬ MemLp (fun x => G (t,x)) 2 volume → slice volume G t = 0) ∧
      Xq C .two f = realX C .two (slice volume G) := by
  obtain ⟨G,hG,he,he'⟩ := hu.borel
  exact ⟨G,hG,he,fun _ ht => slice_zero ht,(Xq_eq C hu).trans (realX_congr C he')⟩

namespace Family

variable {ι : Type*} [Fintype ι] {p b : ι → ℕ} (F : Family C₀ h η s)

abbrev Bundle (p b : ι → ℕ) := ∀ t : Time s, Projection (F.slice t).leaf p b

def entries (G : Time s × X → Full p b) (z : Time s × X) : Ambient p b :=
  frame (F.slice z.1).leaf p b z.2 (G z)

def Constrained (R : F.Bundle p b) (q : Mode) (g : Time s × X → Ambient p b) :=
  Required q fun t => ∀ᵐ x ∂(F.slice t).area, g (t,x) ∈ (R t).fibre x

def Valid (R : F.Bundle p b) (q : Mode) (g : Time s × X → Ambient p b) :=
  Admissible q g (Fourier.ProductL2.slice volume g) ∧ F.Constrained R q g

theorem valid_iff (R : F.Bundle p b) (g : Time s × X → Ambient p b) :
    F.Valid R q g ↔ AEStronglyMeasurable g ((intervalMeasure s).prod volume) ∧
      Required q (fun t => MemLp (fun x => g (t,x)) 2 (F.slice t).area) ∧
      Required q (fun t => ∀ᵐ x ∂volume, (R t).P x (g (t,x)) = g (t,x)) := by
  rw [Valid,area_admissible F,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => required_iff fun t => ?_
  exact ((F.slice t).leaf.P.ae_iff).trans (eventually_congr (.of_forall fun _ => (R t).mem))

open scoped Classical in
def projectedX (R : F.Bundle p b) (q : Mode) (g : Time s × X → Ambient p b) :=
  if F.Constrained R q g then Xq C q g else ⊤

def productNorm (R : F.Bundle p b) (G : Time s × X → Full p b) :=
  F.projectedX C R .two (F.entries G)

theorem projectedX_eq {R : F.Bundle p b} {g : Time s × X → Ambient p b}
    (hg : F.Valid R q g) : F.projectedX C R q g = realX C q (Fourier.ProductL2.slice volume g) := by
  rw [projectedX,if_pos hg.2,Xq_eq C hg.1]

theorem projectedX_valid {R : F.Bundle p b} {g : Time s × X → Ambient p b}
    (hg : F.projectedX C R q g ≠ ⊤) : F.Valid R q g := by
  by_cases hc : F.Constrained R q g
  · rw [projectedX,if_pos hc] at hg
    exact ⟨Xq_admissible C hg,hc⟩
  exact (hg (if_neg hc)).elim

end Family
end Curvature.Optical.Massive
