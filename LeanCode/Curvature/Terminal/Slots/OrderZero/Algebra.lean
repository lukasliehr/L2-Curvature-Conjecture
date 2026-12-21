import Curvature.Terminal.Slots.OrderZero.Terms

/-!
# Curvature formulas in an adapted frame

For `st:fd189-1:curvature-slots` the electric component keeps the
mean-curvature term. Only the ambient Ricci tensor at the point
will be taken to be zero.
-/

open Module
noncomputable section

namespace Curvature.Terminal.Slots

open Tensor.WeightedContractions
open Inputs

/-- The order-zero input equations in an orthonormal spatial basis. -/
structure Equations (A : Inputs) (R : Components) : Prop where
  gram : ∀ i j, metric A i j = delta i j
  symmetry : PairSymm R
  gauss : ∀ i j k l : Spatial,
    R i.succ j.succ k.succ l.succ = spatialModel (ric A) i j k l +
      second A i k * second A j l - second A i l * second A j k
  codazzi : ∀ i j k : Spatial, R i.succ j.succ k.succ 0 =
    -derivative A i j k + derivative A j i k
  electric : ∀ i j : Spatial, R i.succ 0 j.succ 0 =
    ric A i j + (second A).trace * second A i j - ∑ l, second A i l * second A l j

def spatial : Expression 4 2 :=
  [gRic 1 (shuffle ![0,2,1,3] (by decide)),gRic 1 (shuffle ![1,3,0,2] (by decide)),
   gRic (-1) (shuffle ![0,3,1,2] (by decide)),gRic (-1) (shuffle ![1,2,0,3] (by decide)),
   trRic (-(1/2)) (shuffle ![0,1,2,4,3,5] (by decide)),
   trRic (1/2) (shuffle ![0,1,2,5,3,4] (by decide)),
   kk 1 (shuffle ![0,2,1,3] (by decide)),kk (-1) (shuffle ![0,3,1,2] (by decide))]

def single (c : ℝ) : Expression 3 2 :=
  [oneJ (-c) (Equiv.refl _),oneJ c (shuffle ![1,0,2] (by decide))]

def singleFirst (c : ℝ) : Expression 3 2 :=
  [oneJ (-c) (shuffle ![1,2,0] (by decide)),oneJ c (shuffle ![2,1,0] (by decide))]

def double (c : ℝ) : Expression 2 2 :=
  [oneRic c,trKK c (Equiv.refl _),trKK (-c) (shuffle ![2,0,1,3] (by decide))]

variable {A : Inputs} {R : Components} (H : Equations A R)

include H

theorem single_value (c : ℝ) (J : Fin 3 → Spatial) :
    value A (single c) J = c * R (J 0).succ (J 1).succ (J 2).succ 0 := by
  simp only [value,single,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,oneJ_eval]
  change -c * derivative A (J 0) (J 1) (J 2) + c * derivative A (J 1) (J 0) (J 2) = _
  rw [H.codazzi]
  ring

theorem singleFirst_value (c : ℝ) (J : Fin 3 → Spatial) :
    value A (singleFirst c) J = c * R (J 0).succ 0 (J 1).succ (J 2).succ := by
  simp only [value,singleFirst,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,oneJ_eval]
  change -c * derivative A (J 1) (J 2) (J 0) + c * derivative A (J 2) (J 1) (J 0) = _
  rw [H.symmetry.exchange,H.codazzi]
  ring

theorem double_value (c : ℝ) (J : Fin 2 → Spatial) :
    value A (double c) J = c * R (J 0).succ 0 (J 1).succ 0 := by
  simp only [value,double,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    oneRic_eval,trKK_eval]
  change c * ric A (J 0) (J 1) +
    (c * (∑ a, second A a a * second A (J 0) (J 1)) +
      -c * ∑ a, second A (J 0) a * second A a (J 1)) = _
  rw [H.electric,← Finset.sum_mul,show (second A).trace = ∑ a, second A a a from rfl]
  ring

theorem spatial_value (J : Fin 4 → Spatial) :
    value A spatial J = R (J 0).succ (J 1).succ (J 2).succ (J 3).succ := by
  let i := J 0
  let j := J 1
  let k := J 2
  let l := J 3
  simp only [value,spatial,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    gRic_eval,trRic_eval,kk_eval,one_mul,neg_one_mul]
  change metric A i k * ric A j l + (metric A j l * ric A i k +
    (-(metric A i l * ric A j k) + (-(metric A j k * ric A i l) +
    (-(1/2:ℝ) * (∑ a, ric A a a * (metric A i k * metric A j l)) +
    ((1/2:ℝ) * (∑ a, ric A a a * (metric A i l * metric A j k)) +
    (second A i k * second A j l + -(second A i l * second A j k))))))) =
      R i.succ j.succ k.succ l.succ
  rw [H.gauss,spatialModel,show (ric A).trace = ∑ a, ric A a a from rfl]
  simp only [H.gram,← Finset.sum_mul]
  ring

end Curvature.Terminal.Slots
