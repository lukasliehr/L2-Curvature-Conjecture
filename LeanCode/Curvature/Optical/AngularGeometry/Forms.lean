import Curvature.Geometry.Covariant
import Curvature.Geometry.Curvature
import Curvature.Geometry.MetricExtension

/-!
# Multilinear algebra for screen tensors

Products and metric contractions of covariant tensors at one point, for
`st:fm114-1:geometry` and `st:first-angular:algebra`. The contraction of two distinct
slots with the inverse metric is independent of a frame. On tensors which vanish off
the screen it is the sum over any orthonormal screen frame.
-/

open Set Module
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Chart (Form Lin slotAction slotAction_apply covTwo)
open Function (update)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {r s : ℕ}

theorem update_zero (F : V [×r]→L[ℝ] ℝ) (m : Fin r → V) (i : Fin r) : F (update m i 0) = 0 :=
  F.map_coord_zero i (by simp)

/-- Apply a linear map to every slot. -/
def pull (A : V →L[ℝ] V) (F : V [×r]→L[ℝ] ℝ) : V [×r]→L[ℝ] ℝ :=
  F.compContinuousLinearMap fun _ => A

theorem pull_apply (A : V →L[ℝ] V) (F : V [×r]→L[ℝ] ℝ) (m : Fin r → V) :
    pull A F m = F (fun i => A (m i)) := rfl

theorem pull_eq {A : V →L[ℝ] V} (F : V [×r]→L[ℝ] ℝ) {m : Fin r → V} (h : ∀ i, A (m i) = m i) :
    pull A F m = F m := by rw [pull_apply,funext h]

/-! ### Covectors and bilinear forms -/

/-- A covector as a tensor of rank one. -/
def one : (V →L[ℝ] ℝ) →L[ℝ] V [×1]→L[ℝ] ℝ :=
  (continuousMultilinearCurryFin1 ℝ V ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem one_apply (a : V →L[ℝ] ℝ) (m : Fin 1 → V) : one a m = a (m 0) := rfl

/-- The covector of a tensor of rank one. -/
def unone : (V [×1]→L[ℝ] ℝ) →L[ℝ] V →L[ℝ] ℝ :=
  (continuousMultilinearCurryFin1 ℝ V ℝ).toContinuousLinearEquiv.toContinuousLinearMap

theorem unone_apply (F : V [×1]→L[ℝ] ℝ) (X : V) : unone F X = F ![X] := by
  change F (Fin.snoc 0 X) = _
  congr 1
  funext i
  fin_cases i
  rfl

@[simp] theorem unone_one (a : V →L[ℝ] ℝ) : unone (one a) = a :=
  ContinuousLinearMap.ext fun X => by rw [unone_apply,one_apply]; rfl

@[simp] theorem one_unone (F : V [×1]→L[ℝ] ℝ) : one (unone F) = F :=
  ContinuousMultilinearMap.ext fun m => by
    rw [one_apply,unone_apply]
    congr 1
    funext i
    fin_cases i
    rfl

/-- A bilinear form as a tensor of rank two. -/
def two : Form V →L[ℝ] V [×2]→L[ℝ] ℝ := covTwo

theorem two_apply (A : Form V) (m : Fin 2 → V) : two A m = A (m 0) (m 1) := rfl

/-- The bilinear form of a tensor of rank two. -/
def untwo : (V [×2]→L[ℝ] ℝ) →L[ℝ] Form V :=
  (ContinuousLinearMap.compL ℝ V (V [×1]→L[ℝ] ℝ) (V →L[ℝ] ℝ) unone).comp
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => V)
      ℝ).toContinuousLinearEquiv.toContinuousLinearMap

theorem untwo_apply (F : V [×2]→L[ℝ] ℝ) (X Y : V) : untwo F X Y = F ![X,Y] := by
  change unone (F.curryLeft X) Y = _
  rw [unone_apply]
  rfl

@[simp] theorem untwo_two (A : Form V) : untwo (two A) = A := by
  ext X Y
  rw [untwo_apply,two_apply]
  rfl

@[simp] theorem two_untwo (F : V [×2]→L[ℝ] ℝ) : two (untwo F) = F :=
  ContinuousMultilinearMap.ext fun m => by
    rw [two_apply,untwo_apply]
    congr 1
    funext i
    fin_cases i <;> rfl

/-! ### Tensor products -/

section
variable {H : Type*} [DecidableEq (Fin (r+s))] (m : Fin (r+s) → H) (Z : H)

private theorem left_left (i : Fin r) :
    (fun j => update m (Fin.castAdd s i) Z (Fin.castAdd s j)) =
      update (fun j => m (Fin.castAdd s j)) i Z := by
  funext j
  simp only [Function.update_apply,Fin.castAdd_inj]

private theorem left_right (i : Fin r) :
    (fun j => update m (Fin.castAdd s i) Z (Fin.natAdd r j)) = fun j => m (Fin.natAdd r j) := by
  funext j
  refine Function.update_of_ne (fun h => ?_) _ _
  have := congrArg Fin.val h
  simp only [Fin.val_natAdd,Fin.val_castAdd] at this
  omega

private theorem right_right (i : Fin s) :
    (fun j => update m (Fin.natAdd r i) Z (Fin.natAdd r j)) =
      update (fun j => m (Fin.natAdd r j)) i Z := by
  funext j
  simp only [Function.update_apply,Fin.natAdd_inj]

private theorem right_left (i : Fin s) :
    (fun j => update m (Fin.natAdd r i) Z (Fin.castAdd s j)) = fun j => m (Fin.castAdd s j) := by
  funext j
  refine Function.update_of_ne (fun h => ?_) _ _
  have := congrArg Fin.val h
  simp only [Fin.val_natAdd,Fin.val_castAdd] at this
  omega
end

private def product (F : V [×r]→L[ℝ] ℝ) (G : V [×s]→L[ℝ] ℝ) :
    MultilinearMap ℝ (fun _ : Fin (r+s) => V) ℝ where
  toFun m := F (fun i => m (Fin.castAdd s i)) * G (fun i => m (Fin.natAdd r i))
  map_update_add' m k X Y := by
    induction k using Fin.addCases with
    | left i =>
      simp only [left_left,left_right,ContinuousMultilinearMap.map_update_add]
      ring
    | right i =>
      simp only [right_left,right_right,ContinuousMultilinearMap.map_update_add]
      ring
  map_update_smul' m k c X := by
    induction k using Fin.addCases with
    | left i =>
      simp only [left_left,left_right,ContinuousMultilinearMap.map_update_smul,smul_eq_mul]
      ring
    | right i =>
      simp only [right_left,right_right,ContinuousMultilinearMap.map_update_smul,smul_eq_mul]
      ring

private theorem product_le (F : V [×r]→L[ℝ] ℝ) (G : V [×s]→L[ℝ] ℝ) (m : Fin (r+s) → V) :
    ‖product F G m‖ ≤ ‖F‖*‖G‖*∏ i, ‖m i‖ := by
  change ‖F _ * G _‖ ≤ _
  rw [norm_mul,Fin.prod_univ_add]
  calc _ ≤ (‖F‖*∏ i, ‖m (Fin.castAdd s i)‖)*(‖G‖*∏ i, ‖m (Fin.natAdd r i)‖) :=
        mul_le_mul (F.le_opNorm _) (G.le_opNorm _) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The product `F ⊗ G` as a continuous bilinear operation. -/
def tprodL (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (r s : ℕ) :
    (V [×r]→L[ℝ] ℝ) →L[ℝ] (V [×s]→L[ℝ] ℝ) →L[ℝ] V [×(r+s)]→L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ
    (fun F G => (product F G).mkContinuous (‖F‖*‖G‖) (product_le F G))
    (fun _ _ _ => ContinuousMultilinearMap.ext fun _ => add_mul _ _ _)
    (fun _ _ _ => ContinuousMultilinearMap.ext fun _ => mul_assoc _ _ _)
    (fun _ _ _ => ContinuousMultilinearMap.ext fun _ => mul_add _ _ _)
    (fun _ _ _ => ContinuousMultilinearMap.ext fun _ => mul_left_comm _ _ _)) 1
    fun F G => by
      rw [one_mul]
      exact MultilinearMap.mkContinuous_norm_le _ (by positivity) (product_le F G)

/-- The product `F ⊗ G`, with the slots of `F` first. -/
def tprod (F : V [×r]→L[ℝ] ℝ) (G : V [×s]→L[ℝ] ℝ) : V [×(r+s)]→L[ℝ] ℝ := tprodL V r s F G

theorem tprod_apply (F : V [×r]→L[ℝ] ℝ) (G : V [×s]→L[ℝ] ℝ) (m : Fin (r+s) → V) :
    tprod F G m = F (fun i => m (Fin.castAdd s i)) * G (fun i => m (Fin.natAdd r i)) := rfl

/-! ### Contractions -/

/-- Read slot `i` as a linear variable. -/
def curry (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℕ} (i : Fin (r+1)) :
    (V [×(r+1)]→L[ℝ] ℝ) →L[ℝ] V →L[ℝ] V [×r]→L[ℝ] ℝ :=
  (ContinuousMultilinearMap.curryMidEquiv ℝ (fun _ : Fin (r+1) => V) ℝ
    i).toContinuousLinearEquiv.toContinuousLinearMap

theorem curry_apply (i : Fin (r+1)) (F : V [×(r+1)]→L[ℝ] ℝ) (X : V) (m : Fin r → V) :
    curry V i F X m = F (i.insertNth X m : Fin (r+1) → V) := rfl

/-- Insert two vectors into two distinct slots. Slot `i` receives the first one and slot
`i.succAbove j` the second one, so that all ordered pairs of slots occur. -/
def slots (i : Fin (r+2)) (j : Fin (r+1)) (X Y : V) :
    (V [×(r+2)]→L[ℝ] ℝ) →L[ℝ] V [×r]→L[ℝ] ℝ :=
  ((ContinuousLinearMap.apply ℝ (V [×r]→L[ℝ] ℝ) Y).comp (curry V j)).comp
    ((ContinuousLinearMap.apply ℝ (V [×(r+1)]→L[ℝ] ℝ) X).comp (curry V i))

theorem slots_eq (i : Fin (r+2)) (j : Fin (r+1)) (X Y : V) (F : V [×(r+2)]→L[ℝ] ℝ) :
    slots i j X Y F = curry V j (curry V i F X) Y := rfl

theorem slots_apply (i : Fin (r+2)) (j : Fin (r+1)) (X Y : V) (F : V [×(r+2)]→L[ℝ] ℝ)
    (m : Fin r → V) :
    slots i j X Y F m = F (i.insertNth X (j.insertNth Y m) : Fin (r+2) → V) := rfl

/-- The slots `i` and `i.succAbove j` of a tensor as a bilinear form. -/
def pairForm (F : V [×(r+2)]→L[ℝ] ℝ) (i : Fin (r+2)) (j : Fin (r+1)) (m : Fin r → V) : Form V :=
  (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => V) ℝ m).postcomp V).comp (curry V j)).comp
    (curry V i F)

theorem pairForm_apply (F : V [×(r+2)]→L[ℝ] ℝ) (i : Fin (r+2)) (j : Fin (r+1)) (m : Fin r → V)
    (X Y : V) :
    pairForm F i j m X Y = F (i.insertNth X (j.insertNth Y m) : Fin (r+2) → V) := rfl

variable [FiniteDimensional ℝ V]

/-- The metric trace of a bilinear form, `g^{ab} A_{ab}`. -/
def trace (g : Form V) (A : Form V) : ℝ :=
  ∑ a, A (finBasis ℝ V a) (g.inverse ((finBasis ℝ V).coord a).toContinuousLinearMap)

/-- Contraction of the two slots with the inverse metric. -/
def contr (g : Form V) (i : Fin (r+2)) (j : Fin (r+1)) :
    (V [×(r+2)]→L[ℝ] ℝ) →L[ℝ] V [×r]→L[ℝ] ℝ :=
  ∑ a, slots i j (finBasis ℝ V a) (g.inverse ((finBasis ℝ V).coord a).toContinuousLinearMap)

theorem contr_apply (g : Form V) (i : Fin (r+2)) (j : Fin (r+1)) (F : V [×(r+2)]→L[ℝ] ℝ)
    (m : Fin r → V) : contr g i j F m = trace g (pairForm F i j m) := by
  rw [contr,sum_apply,sum_apply]
  rfl

theorem sum_dual {g : Form V} (hg : g.IsInvertible) (hs : ∀ X Y, g X Y = g Y X) (Z : V) :
    ∑ a, g (finBasis ℝ V a) Z • g.inverse ((finBasis ℝ V).coord a).toContinuousLinearMap = Z := by
  refine hg.injective ?_
  simp only [map_sum,map_smul,hg.self_apply_inverse]
  ext X
  conv_rhs => rw [← (finBasis ℝ V).sum_repr X]
  simp only [sum_apply,smul_apply,smul_eq_mul,map_sum,map_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hs Z,mul_comm]
  rfl

/-- A trace against a form which only sees a subspace with orthonormal frame `e`. -/
theorem trace_eq {ι : Type*} [Fintype ι] {g : Form V} (hg : g.IsInvertible)
    (hs : ∀ X Y, g X Y = g Y X) {Q : V →L[ℝ] V} {e : ι → V}
    (he : ∀ X, Q X = ∑ A, g X (e A) • e A) {A : Form V} (hA : ∀ X Y, A (Q X) Y = A X Y) :
    trace g A = ∑ B, A (e B) (e B) := by
  simp only [trace]
  have h (a) : A (finBasis ℝ V a) (g.inverse ((finBasis ℝ V).coord a).toContinuousLinearMap) =
      ∑ B, A (e B) (g (finBasis ℝ V a) (e B) •
        g.inverse ((finBasis ℝ V).coord a).toContinuousLinearMap) := by
    rw [← hA,he]
    simp only [map_sum,map_smul,sum_apply,smul_apply]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← map_sum,sum_dual hg hs]

end Curvature.Optical.AngularGeometry
