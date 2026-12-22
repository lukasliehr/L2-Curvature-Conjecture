import Curvature.Optical.Bootstrap.Resolvent.Products.Linear

/-!
# The two bulk unknowns in the joint estimate

In step 4 of `st:fd112-2:mass`, use the product norm on the L²
classes and the sum of the two mixed Fourier sizes. The component
triangle inequalities apply to arbitrary representatives.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint

open Sharp (Cutoff)
open Sharp.Frame (ListSpace)
open Resolvent (Slab mixed mixed_add mixed_congr mixed_zero)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

abbrev System (s : ℝ) := Slab s (ListSpace 1) × Slab s ℝ

variable (C : Cutoff) {s : ℝ}

def size (x : System s) := mixed C s x.1 + mixed C s x.2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem mixed_class_add (u v : Slab s E) :
    mixed C s (u+v : Slab s E) ≤ mixed C s u + mixed C s v :=
  (mixed_congr C (Lp.coeFn_add u v)).trans_le (mixed_add C s u v)

theorem mixed_class_zero : mixed C s (0 : Slab s E) = 0 :=
  (mixed_congr C (Lp.coeFn_zero _ _ _)).trans (mixed_zero C s E)

theorem size_zero : size C (0 : System s) = 0 := by
  simp only [size,Prod.fst_zero,Prod.snd_zero,mixed_class_zero,add_zero]

theorem size_add (u v : System s) : size C (u+v) ≤ size C u + size C v :=
  (add_le_add (mixed_class_add C u.1 v.1) (mixed_class_add C u.2 v.2)).trans_eq
    (add_add_add_comm _ _ _ _)

end Curvature.Optical.Bootstrap.Joint
