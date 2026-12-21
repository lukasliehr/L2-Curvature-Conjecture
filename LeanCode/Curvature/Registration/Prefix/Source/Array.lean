import Curvature.Registration.Prefix.Source.Lists
import Curvature.Registration.Prefix.JetEnergy.Diagonal

/-!
# Reassembling the covariant tensor wave source

At fixed order, sum the scalar bounds on all words of length
four plus the jet order. The resulting Frobenius length is
exactly that used in the energy estimate. The constant sums
the costs only through the specified order.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Registration.Prefix.Source

open Extension.Classical (Choices Setup)
open Family (Base)
open Commute (Word block pick opposite)
open WeylArray (lorentz metricSymP)
open Slots (jets)

theorem box_trace (R : UnitSlab true) (n : ℕ) (J : Fin (4+n) → Slot) (p : R.M) :
    R.jetBox n p Fin.elim0 J = Commute.trace lorentz (jets R p) (List.ofFn J) := by
  rw [R.jetBox_entry]
  simp only [Commute.trace,lorentz,Matrix.diagonal_apply,ite_mul,zero_mul,Fintype.sum_ite_eq]
  refine Finset.sum_congr rfl fun a _ => congrArg (Connection.sign a * ·) ?_
  rw [← entry_ofFn,Commute.cons_word,Commute.cons_word]
  rfl

theorem box_le_sum (R : UnitSlab true) (n : ℕ) (p : R.M) :
    ‖R.jetBox n p‖ ≤ ∑ J, |R.jetBox n p Fin.elim0 J| := by
  rw [R.jetBox_length]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun J => |R.jetBox n p Fin.elim0 J|) (fun _ _ => abs_nonneg _)

def totalCost (F : FamilyConstants) (ME : ℝ) (j : ℕ) (B C : ℝ) :=
  ∑ n ∈ Finset.range j, 4 ^ (4+n) * listCost F ME j B C n

theorem totalCost_finite (F : FamilyConstants) (ME : ℝ) (j : ℕ) (B C : ℝ) :
    totalCost F ME j B C < ⊤ :=
  ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.mul_lt_top (by finiteness) (listCost_finite ..)

theorem totalCost_ge (F : FamilyConstants) (ME : ℝ) {j n : ℕ} (B C : ℝ) (hn : n < j) :
    4 ^ (4+n) * listCost F ME j B C n ≤ totalCost F ME j B C :=
  Finset.single_le_sum (f := fun q => 4 ^ (4+q) * listCost F ME j B C q)
    (fun _ _ => zero_le) (Finset.mem_range.mpr hn)

namespace Tests

variable {cfg : Choices} {s : Setup cfg} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {N : NormalizedInput s cStar Cext M η} {ι : Type*}
    {P : Family.Registered W F N.toSignedReference ι}
    {j : ℕ} {ηE ME : ℝ} {i : ι} {D : ℕ → ℝ} {B C : ℝ}
    (T : Tests N P i j ηE ME D B C) {n : ℕ} (hn : n < j)

include T hn

theorem component (J : Fin (4+n) → Slot) :
    Bound (measure (P.I i)) (fun p => (P.I i).cap.R.jetBox n p Fin.elim0 J)
      (listCost F ME j B C n * pairs (P.I i) D n) := by
  obtain ⟨K,a,b,c,d,hK⟩ := Slots.separate (List.ofFn J) (by simp)
  have he : K.length = n := by
    have hh := congrArg List.length hK
    simp only [List.length_ofFn,List.length_append,List.length_cons,List.length_nil] at hh
    omega
  refine (T.lists hn K he a b c d).congr ?_
  intro p
  rw [box_trace,hK]

theorem array :
    (P.I i).boxNorm n ≤ totalCost F ME j B C * pairs (P.I i) D n := by
  let I := P.I i
  have he (J : Fin (4+n) → Slot) :
      Bound (measure I) (fun p => |I.cap.R.jetBox n p Fin.elim0 J|)
        (listCost F ME j B C n * pairs I D n) := by
    have h := T.component hn J
    refine ⟨h.cont.abs,le_trans (eLpNorm_mono ?_) h.norm⟩
    intro x
    simp [I]
  refine le_trans (eLpNorm_mono ?_) ((Bound.uniform he).norm.trans ?_)
  · intro p
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (box_le_sum _ _ _).trans (Real.le_norm_self _)
  · simp only [Slot,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc]
    exact mul_le_mul_left (totalCost_ge F ME B C hn) _

end Tests
end Curvature.Registration.Prefix.Source
