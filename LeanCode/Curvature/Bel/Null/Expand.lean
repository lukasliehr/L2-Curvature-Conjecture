import Curvature.Bel.Null
import Curvature.Bel.QComponents

/-!
# Screen entries in the observer frame

Expand the two null rays in the actual frame before applying the
alternating identities on pairs. In a reversed pair each component
changes sign, including in the incoming beta term.
-/

open Module
noncomputable section

namespace Curvature.Bel.Null

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {b : Basis Slot ℝ V} {F : Tensor V 0 4}

theorem value_add0 (F : Tensor V 0 4) (x y z w t : V) :
    value F (x + t) y z w = value F x y z w + value F t y z w := by
  have he (r : V) : ![r,y,z,w] =
      Function.update ![0,y,z,w] (0 : Slot) r := by
    funext k
    fin_cases k <;> rfl
  unfold value
  rw [he,he x,he t,MultilinearMap.map_update_add]

theorem value_sub0 (F : Tensor V 0 4) (x y z w t : V) :
    value F (x - t) y z w = value F x y z w - value F t y z w := by
  have he (r : V) : ![r,y,z,w] =
      Function.update ![0,y,z,w] (0 : Slot) r := by
    funext k
    fin_cases k <;> rfl
  unfold value
  rw [he,he x,he t,MultilinearMap.map_update_sub]

theorem value_add1 (F : Tensor V 0 4) (x y z w t : V) :
    value F x (y + t) z w = value F x y z w + value F x t z w := by
  have he (r : V) : ![x,r,z,w] =
      Function.update ![x,0,z,w] (1 : Slot) r := by
    funext k
    fin_cases k <;> rfl
  unfold value
  rw [he,he y,he t,MultilinearMap.map_update_add]

theorem value_sub1 (F : Tensor V 0 4) (x y z w t : V) :
    value F x (y - t) z w = value F x y z w - value F x t z w := by
  have he (r : V) : ![x,r,z,w] =
      Function.update ![x,0,z,w] (1 : Slot) r := by
    funext k
    fin_cases k <;> rfl
  unfold value
  rw [he,he y,he t,MultilinearMap.map_update_sub]

theorem value_add2 (F : Tensor V 0 4) (x y z w t : V) :
    value F x y (z + t) w = value F x y z w + value F x y t w := by
  have he (r : V) : ![x,y,r,w] =
      Function.update ![x,y,0,w] (2 : Slot) r := by
    funext k
    fin_cases k <;> rfl
  unfold value
  rw [he,he z,he t,MultilinearMap.map_update_add]

theorem value_sub2 (F : Tensor V 0 4) (x y z w t : V) :
    value F x y (z - t) w = value F x y z w - value F x y t w := by
  have he (r : V) : ![x,y,r,w] =
      Function.update ![x,y,0,w] (2 : Slot) r := by
    funext k
    fin_cases k <;> rfl
  unfold value
  rw [he,he z,he t,MultilinearMap.map_update_sub]

theorem value_add3 (F : Tensor V 0 4) (x y z w t : V) :
    value F x y z (w + t) = value F x y z w + value F x y z t := by
  have he (r : V) : ![x,y,z,r] =
      Function.update ![x,y,z,0] (3 : Slot) r := by
    funext k
    fin_cases k <;> rfl
  unfold value
  rw [he,he w,he t,MultilinearMap.map_update_add]

theorem rho_eq (b : Basis Slot ℝ V) (h : PairSkew (value F)) :
    rho b F = WeylArray.E (entries b F) 2 2 := by
  change _ = entries b F 0 3 0 3
  rw [entries_apply]
  simp only [rho,incoming,outgoing,value_sub0,value_add1,value_sub2,value_add3,
    h.first_diag,h.second_diag,h.first (b 3) (b 0),h.second _ _ (b 3) (b 0)]
  ring

theorem beta_eq (b : Basis Slot ℝ V) (h : PairSkew (value F)) (i : Index) :
    beta b F i = -entries b F 0 i.castSucc.succ 0 3 + entries b F i.castSucc.succ 3 0 3 ∧
    betaBar b F i = -entries b F 0 i.castSucc.succ 0 3 - entries b F i.castSucc.succ 3 0 3 := by
  simp only [beta,betaBar,incoming,outgoing,axis,value_add1,value_sub1,value_sub2,value_add3,
    h.second_diag,h.second _ _ (b 3) (b 0),h.first (b i.castSucc.succ) (b 0),entries_apply]
  constructor <;> ring

theorem alpha_eq (b : Basis Slot ℝ V) (F : Tensor V 0 4) (i j : Index) :
    let a := i.castSucc.succ
    let d := j.castSucc.succ
    alpha b F i j = entries b F 0 a 0 d + entries b F 0 a 3 d +
      (entries b F 3 a 0 d + entries b F 3 a 3 d) := by
  simp only [alpha,Matrix.of_apply,outgoing,axis,value_add0,value_add2,entries_apply]
  ring

end Curvature.Bel.Null
