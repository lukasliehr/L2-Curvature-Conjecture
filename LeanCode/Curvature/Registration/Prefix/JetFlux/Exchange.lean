import Curvature.Registration.Prefix.JetFlux.Words
import Curvature.Registration.Prefix.Slots.Exchange

/-!
# Moving the first derivative through the ordered prefix

For `jet:flux`, each adjacent interchange is the differentiated
Ricci action. Count the subsets, suffix positions and two contracted
indices before taking the signed trace. The reordered trace vanishes
by the differentiated vacuum divergence, also at the included caps.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Prefix.JetFlux
open ScalarRegion (projection)

open Slots (w)
open Commute (pick opposite)
open JetTrace (single_le sum_bound)

variable (R : UnitSlab true) (p : R.M) {q : ℕ}

def products (R : UnitSlab true) (q : ℕ) (p : R.M) :=
  ∑ d ∈ Finset.range q, R.sizeAt d p * R.sizeAt (q-1-d) p

theorem products_nonneg (q : ℕ) : 0 ≤ products R q p :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (R.sizeAt_nonneg _ _) (R.sizeAt_nonneg _ _)

theorem word_bound {l : List Slot} (hl : l.length = 4+q) :
    |w l R p| ≤ R.sizeAt q p := by
  obtain ⟨J,rfl⟩ := Commute.word_eq hl
  rw [Slots.w_ofFn]
  exact single_le (fun j => R.w q j p) J

theorem pair_bound {l k : List Slot} (hl : 4 ≤ l.length) (hk : 4 ≤ k.length)
    (he : l.length+k.length = 7+q) : |w l R p * w k R p| ≤ products R q p := by
  let d := l.length-4
  have hd : d < q := by unfold d; omega
  rw [abs_mul]
  refine (mul_le_mul (word_bound R p (l := l) (q := d) (by unfold d; omega))
    (word_bound R p (l := k) (q := q-1-d) (by unfold d; omega))
    (abs_nonneg _) (R.sizeAt_nonneg _ _)).trans ?_
  exact Finset.single_le_sum (f := fun t => R.sizeAt t p * R.sizeAt (q-1-t) p)
    (fun t _ => mul_nonneg (R.sizeAt_nonneg _ _) (R.sizeAt_nonneg _ _)) (Finset.mem_range.mpr hd)

def swapCount (q : ℕ) := (2:ℝ)^q * ((q+4:ℕ) * (4*4:ℝ))

theorem swapCount_nonneg (q : ℕ) : 0 ≤ swapCount q := by unfold swapCount; positivity

theorem swap_bound (A : List Slot) (a b : Slot) (l : List Slot) (hl : 4 ≤ l.length)
    (he : A.length+2+l.length = 5+q) :
    |w (A ++ a::b::l) R p - w (A ++ b::a::l) R p| ≤ swapCount q * products R q p := by
  have hs := congrFun (congrFun (Slots.swap A a b hl) R) p
  simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul] at hs
  rw [hs]
  have hL (i j : Slot) : |WeylArray.lorentz i j| ≤ 1 := by
    rw [WeylArray.lorentz,Matrix.diagonal_apply,WeylArray.sign]
    split_ifs <;> norm_num
  have hb (S : Fin A.length → Bool) (t : Fin l.length) (i j : Slot) :
      |WeylArray.lorentz i j *
        (w (pick A S ++ [a,b,l.get t,j]) R p * w (pick A (opposite S) ++ l.set t.val i) R p)| ≤
        products R q p := by
    rw [abs_mul]
    have hn := Commute.pick_length A S
    refine (mul_le_of_le_one_left (abs_nonneg _) (hL i j)).trans
      (pair_bound R p ?_ ?_ ?_) <;> simp only [List.length_append,List.length_set,
        List.length_cons,List.length_nil] <;> omega
  have hm := sum_bound fun S => sum_bound fun t => sum_bound fun i => sum_bound (hb S t i)
  simp only [Fintype.card_fun,Fintype.card_bool,Slot,Fintype.card_fin,Nat.cast_ofNat,Nat.cast_pow] at hm
  refine hm.trans ?_
  have hq : A.length ≤ q := by omega
  have hp := products_nonneg R p q
  rw [swapCount,mul_assoc,mul_assoc,mul_assoc]
  gcongr
  · norm_num
  · omega

theorem move_bound (A I : List Slot) (a b c d e : Slot) (he : A.length + I.length = q) :
    |w (A ++ a::(I ++ [b,c,d,e])) R p - w ((A ++ I) ++ [a,b,c,d,e]) R p| ≤
      I.length * (swapCount q * products R q p) := by
  induction I generalizing A with
  | nil => simp
  | cons i l ih =>
    have h₁ := swap_bound R p (q := q) A a i (l ++ [b,c,d,e]) (by simp) (by simp at he ⊢; omega)
    have h₂ := ih (A ++ [i]) (by simp at he ⊢; omega)
    rw [List.cons_append]
    simp only [List.append_assoc,List.singleton_append] at h₂
    refine (abs_sub_le _ (w (A ++ i::a::(l ++ [b,c,d,e])) R p) _).trans ?_
    rw [List.append_assoc,List.cons_append,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_comm ((l.length:ℝ)*_)]
    exact add_le_add h₁ h₂

def rows (I : List Slot) (b c d : Slot) (a e : Slot) := w (a::(I ++ [e,b,c,d])) R p

theorem trace_bound (I : List Slot) (b c d : Slot) (hI : I.length = q) :
    |signed (rows R p I b c d)| ≤ 4 * (q * (swapCount q * products R q p)) := by
  let X := rows R p I b c d
  let Y (a : Slot) := w (I ++ [a,a,b,c,d]) R p
  let D := q * (swapCount q * products R q p)
  have he (a : Slot) : |X a a - Y a| ≤ D := by
    simpa only [X,Y,rows,D,List.nil_append,hI] using move_bound R p [] I a a b c d (by simpa using hI)
  have hz : Y 0 = ∑ i : Spatial, Y i.succ := by
    have hu := congrFun (congrFun (Slots.time_div I b c d) R) p
    simp only [Finset.sum_apply] at hu
    exact hu
  have hh : |∑ i : Spatial, (X i.succ i.succ - Y i.succ)| ≤ 3*D := by
    simpa only [Spatial,Fintype.card_fin,Nat.cast_ofNat] using sum_bound (fun i : Spatial => he i.succ)
  have hid : signed X = (∑ i : Spatial, (X i.succ i.succ - Y i.succ)) - (X 0 0 - Y 0) := by
    rw [signed,Finset.sum_sub_distrib,hz]
    ring
  change |signed X| ≤ 4*D
  rw [hid]
  exact (abs_sub _ _).trans ((add_le_add hh (he 0)).trans_eq (by ring))

end Curvature.Registration.Prefix.JetFlux
