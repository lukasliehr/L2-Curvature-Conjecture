import Curvature.Registration.Prefix.Budgets.Majorants
import Curvature.Registration.UnitAtoms

/-!
# Differentiated atoms on the original terminal slab

The labels and weighted coefficient classes in `st:fd195-2:budgets`
are supplied before restriction to a window. All orders use one
phase family and the same birth times. The estimate on a fixed
spatial word includes every ordered choice of the additional
direction and all matrix indices.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration

open Extension.Classical (Choices Setup)
open Angular (Sphere)
open Curvature.Terminal
open Prefix
local notation "b₄" => (EuclideanSpace.basisFun (Fin 4) ℝ)
universe u v w z a b

namespace Family.Base

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow.{u,v,w,z} K v₀} {A : SignedReference.{a,b} s cStar Cext M η}
    (I : Base W F A) (B : Terminal.Bounds.{a,b,z,z,v,w} A.normalized)
    (hs : 2*M*η ≤ 1/2)

def sources := Labels.sources I.cap.B.phases

def spectra : Terminal.Spectra I.cap.B := B.spectra I.joinedPair

def atoms (hs : 2*M*η ≤ 1/2) : Cartan.PhaseFamily I.cap.R.cartan 2 Labels.ν :=
  I.sources.family (by norm_num)
    (fun i θ p => ((I.cap.B.bounds.phase i).small hs θ p).1)

theorem retained : I.sources.Retains (I.atoms hs) :=
  I.sources.retains (by norm_num)
    (fun i θ p => ((I.cap.B.bounds.phase i).small hs θ p).1)

theorem atom_cut (γ : Labels.Γ) :
    (I.atoms hs).cut γ = Icc (-1) (-(Labels.time γ).val) := by
  rw [(I.retained hs).cut_eq I.sources,I.sources.terminal_cut]
  change Icc (-1) ((-1:ℝ) * (Labels.time γ).val) = _
  rw [neg_one_mul]

theorem represented_entry (p : ℕ) (l : Word p) (k : Spatial) (i j : Slot) :
    (I.atoms hs).Represents b₄ ((I.spectra B).coeff p l k i j).c I.cap.R.J.carrier
      (Orders.entry I.cap.R p l k i j) :=
  ((I.spectra B).coeff p l k i j).represented (by norm_num : (1:ℝ) ≤ 2)
    (fun h θ y => ((I.cap.B.bounds.phase h).small hs θ y).1)
    ((I.spectra B).represents p l k i j)

theorem spectral_bound (p : ℕ) :
    (I.spectra B).cost p ≤ ENNReal.ofReal (B.C p) * I.majorant p :=
  B.atom_cost I.joinedPair p

theorem spectral_finite (p : ℕ) : (I.spectra B).cost p < ⊤ :=
  (I.spectral_bound B p).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (I.majorant_finite B p))

variable {p : ℕ} (l : Word p)

def wordCost : ℝ≥0∞ :=
  ∑ r : Spatial, ∑ k : Spatial, ∑ i : Slot, ∑ j : Slot,
    ((I.spectra B).coeff (p+1) (Fin.cons r l) k i j).c.budget

theorem word_cost_bound :
    I.wordCost B l ≤ ENNReal.ofReal (B.C (p+1)) * I.budget (p+1) := by
  have he : Function.Injective (fun r : Spatial => (Fin.cons r l : Word (p+1))) := by
    intro x y h
    simpa using congrFun h 0
  refine le_trans ?_ ((I.spectral_bound B (p+1)).trans
    (mul_le_mul_right (I.majorant_le_budget (p+1)) _))
  classical
  let f (m : Word (p+1)) := ∑ k, ∑ i, ∑ j, ((I.spectra B).coeff (p+1) m k i j).c.budget
  let S := Finset.univ.image (fun r : Spatial => (Fin.cons r l : Word (p+1)))
  have hh : I.wordCost B l = ∑ m ∈ S, f m := by rw [Finset.sum_image he.injOn]; rfl
  rw [hh]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => zero_le

theorem leading_entry (R : UnitSlab true) (r k : Spatial) (i j : Slot) :
    Orders.entry R (p+1) (Fin.cons r l) k i j =
      Connection.D (𝓡∂ 4) (R.C.e r.succ) (Orders.entry R p l k i j) := by
  funext x
  rw [Orders.entry,Orders.ordered_succ,Fin.cons_zero,Fin.tail_cons]
  rfl

theorem represented_leading (r k : Spatial) (i j : Slot) :
    (I.atoms hs).Represents b₄ ((I.spectra B).coeff (p+1) (Fin.cons r l) k i j).c
      I.cap.R.J.carrier (Connection.D (𝓡∂ 4) (I.cap.R.C.e r.succ)
        (Orders.entry I.cap.R p l k i j)) := by
  rw [← leading_entry]
  exact I.represented_entry B hs _ _ _ _ _

end Family.Base
end Curvature.Registration
