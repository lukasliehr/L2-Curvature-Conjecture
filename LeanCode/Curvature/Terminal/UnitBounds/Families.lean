import Curvature.LowReference.LabelTransport.Fields
import Curvature.LowReference.UnitBudgets.Result
import Curvature.Terminal.Bounds.Orders

/-!
# One family at each entry

Step 4 of `st:a21-terminal-packet:actual`. For a unit slab with two phases take one weighted
frequency class with one joint representative for every mixed entry of `d^j B`, `j ≥ 0`, over the
labels `Γ` of `st:fd180-6:labels`. The classes of the order zero are the ones of signed field (4),
and on a terminal slab the same choice gives the representations of `terminal:bounds`. The cost of
the order j is the sum of the budgets over all words and entries.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Terminal.UnitBounds

open LowReference.LabelTransport (entry)
open Recovery.AtomData (EntryIndex)
open Registration (SignedAtoms SignedWitness UnitCoefficient UnitPhase UnitSlab)
open Registration.Prefix (Labels.sources)

variable {terminal : Bool} {R : UnitSlab.{0} terminal} {ph : Fin 2 → UnitPhase R}

/-- One class for every entry of `d^j B` for all `j ≥ 0`, with its representation of the entry, the
paired zero position and the budget `G j a`. -/
structure EntryClasses (R : UnitSlab.{0} terminal) (ph : Fin 2 → UnitPhase R)
    (G : ∀ j : ℕ, EntryIndex j → ℝ≥0∞) where
  coeff : ∀ j : ℕ, EntryIndex j → UnitCoefficient (Labels.sources ph)
  represents : ∀ (j : ℕ) (a : EntryIndex j),
    (coeff j a).Represents (entry R a.1 a.2.1 a.2.2.1 a.2.2.2)
  zero : ∀ (j : ℕ) (a : EntryIndex j) γ, (coeff j a).f (γ,0) = 0
  budget : ∀ (j : ℕ) (a : EntryIndex j), (coeff j a).c.budget = G j a

namespace EntryClasses

variable {G : ∀ j : ℕ, EntryIndex j → ℝ≥0∞}

theorem sum_entries (j : ℕ) (f : EntryIndex j → ℝ≥0∞) :
    ∑ a, f a = ∑ w, ∑ k, ∑ u, ∑ v, f (w,k,u,v) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]

/-- Signed field (4) with the classes of the order zero. -/
def atoms (E : EntryClasses R ph G) {H : ℝ} (h : ∑ a, G 0 a ≤ ENNReal.ofReal H) :
    SignedAtoms (Labels.sources ph) H where
  coeff i j k := E.coeff 0 (Fin.elim0,i,j,k)
  represents i j k := E.represents 0 (Fin.elim0,i,j,k)
  budget := by
    refine le_trans (le_of_eq ?_) h
    rw [sum_entries]
    refine Eq.trans ?_ (Fintype.sum_unique
      (fun w : Fin 0 → Fin 3 => ∑ i, ∑ j, ∑ k, G 0 (w,i,j,k))).symm
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => (E.budget 0 _).trans (congrArg (G 0) ?_)
    exact Prod.ext (Subsingleton.elim _ _) rfl

/-- The representations of `terminal:bounds` for a terminal member with these phases. -/
def spectra {M η : ℝ} {W : SignedWitness.{0,0} true M η} (E : EntryClasses W.R W.phases G) :
    Spectra W where
  coeff p w k u v := E.coeff p (w,k,u,v)
  zero p w k u v := E.zero p (w,k,u,v)
  represents p w k u v := E.represents p (w,k,u,v)

theorem spectra_cost {M η : ℝ} {W : SignedWitness.{0,0} true M η}
    (E : EntryClasses W.R W.phases G) (p : ℕ) : E.spectra.cost p = ∑ a, G p a := by
  rw [sum_entries]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => E.budget p (w,k,u,v)

end EntryClasses

end Curvature.Terminal.UnitBounds
