import Curvature.Registration.Prefix.Budgets.Chart
import Curvature.Registration.Prefix.Budgets.High
import Curvature.Registration.Prefix.Budgets.Atoms
import Curvature.Registration.Prefix.Budgets.Conditions

/-!
# Reference majorants on the actual window

Lemma `st:fd195-2:budgets`. The chosen terminal signed record supplies
one fixed sequence of budgets. The estimates through j use no constants
above j. Uniform constants affect the product bound only once, regardless
of how many factors have order zero.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family.Base

open Extension.Classical (Choices Setup)
open Curvature.Terminal
open Prefix Prefix.Jets
universe u v w z a b
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow.{u,v,w,z} K v₀} {A : SignedReference.{a,b} s cStar Cext M η}
    (I : Base W F A) (B : Terminal.Bounds.{a,b,z,z,v,w} A.normalized)
    {j : ℕ} (hj : 1 ≤ j)

include hj in
theorem majorants : Majorants j I.Dq (F.C'*η) (B.L j) :=
  ⟨zero_lt_one.trans_le (B.one_L j),I.Dq_zero,fun q _ => I.Dq_lower B q,
    (I.Dq_mono B).monotoneOn _,I.Dq_product B hj⟩

theorem cost_bound {p j : ℕ} (hp : p ≤ j) :
    ENNReal.ofReal (B.C p) * I.budget p ≤ ENNReal.ofReal (orderCost B.C j * I.Dq p) := by
  rw [ENNReal.ofReal_mul (zero_le_one.trans (orderCost_ge B j)),I.ofReal_Dq B]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_orderCost B hp)) _

theorem coefficients (j : ℕ) :
    Coefficients I j I.Dq M (coefficientCost F B.C j) := by
  have hc := coefficientCost_ge B F j
  have hb (p : ℕ) (hp : p ≤ j) : ENNReal.ofReal (B.C p) * I.budget p ≤
      ENNReal.ofReal (coefficientCost F B.C j * I.Dq p) :=
    (I.cost_bound B hp).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hc ENNReal.toReal_nonneg))
  exact ⟨zero_lt_one.trans_le A.comparison,
    zero_lt_one.trans_le ((orderCost_ge B j).trans hc),I.Z_bound,
    fun p h hp l β => (I.error_cylinder B p h l β).trans (hb p hp.le),
    fun _ _ hs p hp => (I.ordered_cylinder B p).trans (hb p (hp.trans hs.le)),
    fun _ _ hs p hp => I.uniform_top B (hp.trans_lt hs)⟩

theorem restricted_word_cost {p : ℕ} (l : Word p) :
    (∑ h : AtomIndex, ((I.spectra B).coeff (p+1) (Fin.cons h.val.1 l)
      h.val.2.1 h.val.2.2.1 h.val.2.2.2).c.budget) ≤ I.wordCost B l := by
  classical
  let f (h : Spatial × Spatial × Slot × Slot) :=
    ((I.spectra B).coeff (p+1) (Fin.cons h.1 l) h.2.1 h.2.2.1 h.2.2.2).c.budget
  have he : I.wordCost B l = ∑ h, f h := by simp [wordCost,f,Fintype.sum_prod_type]
  rw [he]
  refine Eq.trans_le ?_ (Finset.sum_le_sum_of_subset
    (f := f) (Finset.subset_univ (Finset.univ.image (Subtype.val : AtomIndex → _))))
  rw [Finset.sum_image Subtype.val_injective.injOn]

def representations (j : ℕ) (hs : 2*M*η ≤ 1/2) :
    Atoms.{u,v,w,z,a,b,0} I j I.Dq (orderCost B.C j) where
  pos := zero_lt_one.trans_le (orderCost_ge B j)
  rep p _ l h :=
    { sources := I.sources
      family := I.atoms hs
      retains := I.retained hs
      coefficient := ((I.spectra B).coeff (p+1) (Fin.cons h.val.1 l)
        h.val.2.1 h.val.2.2.1 h.val.2.2.2).c
      represents := I.represented_leading B hs l h.val.1 h.val.2.1 h.val.2.2.1 h.val.2.2.2 }
  profile p _ l h := ((I.spectra B).coeff (p+1) (Fin.cons h.val.1 l)
    h.val.2.1 h.val.2.2.1 h.val.2.2.2).profile
  cost _ hp l := (I.restricted_word_cost B l).trans
    ((I.word_cost_bound B l).trans (I.cost_bound B hp))

include hj in
theorem budgets (hs : 2*M*η ≤ 1/2) :
    Majorants j I.Dq (F.C'*η) (B.L j) ∧
    Coefficients I j I.Dq M (coefficientCost F B.C j) ∧
    Nonempty (Atoms.{u,v,w,z,a,b,0} I j I.Dq (orderCost B.C j)) :=
  ⟨I.majorants B hj,I.coefficients B j,⟨I.representations B j hs⟩⟩

end Curvature.Registration.Family.Base
