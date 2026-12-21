import Curvature.Registration.Prefix.JetFlux.Exchange

/-!
# Pointwise flux in the first curvature slot

For `jet:flux`, the auxiliary list includes every remaining derivative
slot and every remaining curvature slot. Apply the moving-frame
identity in the scalar components before the algebraic projections.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Prefix.JetFlux
open ScalarRegion (projection)

open JetTrace (slots slots_pos single_le sum_bound)
open Slots (w)
open Angular (Sphere)
open ScalarRegion (normalEntry fullDerivative derivativeLength)
variable {R : UnitSlab true} (P : UnitPhase R) (θ : Sphere) (p : R.M)

def faceDerivative (P : UnitPhase R) (θ : Sphere) (q : ℕ) (p : R.M) :=
  derivativeLength (fullDerivative R.C (R.w q) p (P.L θ p))

theorem face_nonneg (q : ℕ) : 0 ≤ faceDerivative P θ q p := Real.sqrt_nonneg _

def connectionTerm (R : UnitSlab true) (q : ℕ) (p : R.M) :=
  R.arrayLength R.C.A p * R.sizeAt q p

theorem connection_nonneg (R : UnitSlab true) (p : R.M) (q : ℕ) :
    0 ≤ connectionTerm R q p := mul_nonneg (Real.sqrt_nonneg _) (R.sizeAt_nonneg _ _)

def rowCost (P : UnitPhase R) (θ : Sphere) (q : ℕ) (p : R.M) :=
  faceDerivative P θ q p + 4*(slots q * connectionTerm R q p)

def direct (R : UnitSlab true) {q : ℕ} (J : Fin (4+q) → Slot) (p : R.M) (a : Slot) :=
  Connection.D (𝓡∂ 4) (R.C.e a) (R.w q J) p

theorem d_components {q : ℕ} (J : Fin (4+q) → Slot) :
    |along (n P θ p) (direct R J p)| ≤ faceDerivative P θ q p ∧
    ∀ i, |screen (n P θ p) (direct R J p) i| ≤ faceDerivative P θ q p := by
  let d := fullDerivative R.C (R.w q) p (P.L θ p)
  have he := Finset.single_le_sum (f := fun K => (d K).1 ^ 2 + ∑ i, (d K).2 i ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ J)
  constructor
  · rw [show along _ (direct R J p) = (d J).1 from along_derivative P θ p _]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact (le_add_of_nonneg_right (by positivity)).trans he
  · intro i
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact (Finset.single_le_sum (f := fun j => (d J).2 j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_left (sq_nonneg _)).trans he)

theorem connection_error (R : UnitSlab true) {q : ℕ} (J : Fin (4+q) → Slot)
    (p : R.M) (a : Slot) :
    |direct R J p a - w (a::List.ofFn J) R p| ≤ slots q * connectionTerm R q p := by
  have he : direct R J p a =
      R.w (q+1) (Fin.cons (α := fun _ => Slot) a J) p +
      ∑ i, ∑ k, R.C.A a p k (J i) * R.w q (Function.update J i k) p :=
    ScalarRegion.ConnectionProducts.jet_derivative R.C Bel.basis q J a p
  erw [he,← Commute.cons_word,Slots.w_ofFn R (q := q+1),add_sub_cancel_left]
  refine (sum_bound fun i => sum_bound (a := connectionTerm R q p) fun k => ?_).trans_eq ?_
  · rw [abs_mul]
    exact mul_le_mul (R.A_component _ _ _ _) (single_le (fun j => R.w q j p) _)
      (abs_nonneg _) (Real.sqrt_nonneg _)
  · simp only [Fintype.card_fin,Nat.cast_ofNat,slots,connectionTerm,mul_assoc]

theorem directional {q : ℕ} (l : List Slot) (hl : l.length = 4+q) :
    |along (n P θ p) (fun a => w (a::l) R p)| ≤ rowCost P θ q p ∧
    ∀ i, |screen (n P θ p) (fun a => w (a::l) R p) i| ≤ rowCost P θ q p := by
  obtain ⟨J,rfl⟩ := Commute.word_eq hl
  let E := direct R J p - (fun a => w (a::List.ofFn J) R p)
  have he (a : Slot) : |E a| ≤ slots q * connectionTerm R q p := connection_error R J p a
  have hid : (fun a => w (a::List.ofFn J) R p) = direct R J p - E := (sub_sub_cancel _ _).symm
  obtain ⟨hl,hs⟩ := d_components P θ p J
  rw [hid,along_sub]
  refine ⟨(abs_sub _ _).trans (add_le_add hl (along_bound (unit P θ p) he)),fun i => ?_⟩
  rw [screen_sub]
  exact (abs_sub _ _).trans (add_le_add (hs i) (screen_bound (unit P θ p) he i))

def entryCost (q : ℕ) := 8 + 32*slots q + 4*(q*swapCount q)

def pointFactor (q : ℕ) :=
  (Fintype.card (Fin (3+(q+1)) → Slot) : ℝ) * entryCost q

theorem point_nonneg (q : ℕ) : 0 ≤ pointFactor q := by
  have := slots_pos q
  have := swapCount_nonneg q
  unfold pointFactor entryCost
  positivity

theorem numerical (q : ℕ) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    8 * (x + 4*(slots q*y)) + 4*(q*(swapCount q*z)) ≤ entryCost q*(x+y+z) := by
  have ha := slots_pos q
  have hb := swapCount_nonneg q
  calc
    _ = 8*x + 32*slots q*y + 4*(q*swapCount q)*z := by ring
    _ ≤ 8*(x+y+z) + 32*slots q*(x+y+z) + 4*(q*swapCount q)*(x+y+z) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right hy).trans (le_add_of_nonneg_right hz)) (by norm_num))
        (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left hx).trans
          (le_add_of_nonneg_right hz)) (by positivity)))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (add_nonneg hx hy)) (by positivity))
    _ = _ := by unfold entryCost; ring

theorem entry_bound (q : ℕ) (J : Fin (3+(q+1)) → Slot) :
    |Tensor.components (R.C.frame p) 0 _ (R.insertL (q+1) P θ p) (Fin.elim0,J)| ≤
      entryCost q * (faceDerivative P θ q p + connectionTerm R q p + products R q p) := by
  obtain ⟨a,I,b,c,d,hI,he⟩ := slot_word q J
  have hv (e : Slot) := directional P θ p (q := q) (I ++ [e,b,c,d]) (by simp [hI]; omega)
  rw [R.insertL_component,contraction]
  have hw (k : Slot) :
      R.w (q+1) (((UnitSlab.firstCurvature (q+1)).insertNth (α := fun _ => Slot) k J) ∘
        Fin.cast (Nat.succ_add 3 (q+1))) p = rows R p I b c d a k := by
    rw [← Slots.w_ofFn,he k]
    rfl
  simp_rw [hw]
  exact (row_bound (n P θ p) (rows R p I b c d) (unit P θ p) (trace_bound R p I b c d hI)
    (fun e => (hv e).1) (fun e => (hv e).2) a).trans
      (numerical q _ _ _ (face_nonneg P θ p q) (connection_nonneg R p q) (products_nonneg R p q))

theorem pointwise (q : ℕ) :
    Regional.length R (R.insertL (q+1) P θ) p ≤
      pointFactor q * (faceDerivative P θ q p + connectionTerm R q p + products R q p) := by
  let f (J : Fin (3+(q+1)) → Slot) :=
    Tensor.components (R.C.frame p) 0 _ (R.insertL (q+1) P θ p) (Fin.elim0,J)
  rw [Regional.length_eq,pointFactor,mul_assoc]
  refine le_trans (b := ∑ J, |f J|) ?_ ?_
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (f := fun J => |f J|) (fun _ _ => abs_nonneg _)
  · exact (Finset.sum_le_sum (fun J _ => entry_bound P θ p q J)).trans_eq
      (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul])

end Curvature.Registration.Prefix.JetFlux
