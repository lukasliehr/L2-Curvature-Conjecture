import Curvature.Registration.Prefix.Source.Atoms
import Curvature.Registration.Prefix.Commute.Exchange

/-!
# The angular contraction at a fixed derivative word

Steps 2 and 3 of `jet:source`. The insertion is performed after
all derivative slots and before the three fixed curvature slots.
A single contraction against all four components can therefore
be estimated on every retained phase cut.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Prefix.Source

open Extension.Classical (Choices Setup)
open Angular (Sphere)
open Family (Base)
open Commute (Word entries)
open WeylArray (sign)
open UnitSlab (firstCurvature)

theorem ofFn_cast {m n : ℕ} (h : m = n) (J : Fin n → Slot) :
    List.ofFn (J ∘ Fin.cast h) = List.ofFn J := by
  subst n
  rfl

theorem inserted_word (l : Word) (b c d : Slot) :
    ∃ J : Fin (3+l.length) → Slot, ∀ i : Slot,
      List.ofFn ((firstCurvature l.length).insertNth (α := fun _ => Slot) i J) =
        l ++ [i,b,c,d] := by
  induction l with
  | nil =>
    obtain ⟨J,hJ⟩ := Commute.word_eq (l := [b,c,d]) (n := 3) rfl
    refine ⟨J,fun i => ?_⟩
    change List.ofFn ((0 : Fin (3+1)).insertNth (α := fun _ => Slot) i J) = _
    rw [Fin.insertNth_zero',Commute.cons_word,← hJ]
    rfl
  | cons a l ih =>
    obtain ⟨J,hJ⟩ := ih
    refine ⟨Fin.cons a J,fun i => ?_⟩
    change List.ofFn ((firstCurvature l.length).succ.insertNth (α := fun _ => Slot)
      i (Fin.cons a J)) = _
    rw [Fin.insertNth_succ_cons,Commute.cons_word,hJ]
    rfl

theorem component_bound (R : UnitSlab true) {m : ℕ} (U : Regional.Field R m) (p : R.M)
    (j : Fin m → Slot) :
    |Tensor.components (R.C.frame p) 0 m (U p) (Fin.elim0,j)| ≤ Regional.length R U p := by
  rw [Regional.length_eq]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sq_abs,Real.sq_sqrt (by positivity)]
  exact Finset.single_le_sum (f := fun k : Fin m → Slot =>
    Tensor.components (R.C.frame p) 0 m (U p) (Fin.elim0,k) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

variable (R : UnitSlab true) (l : Word) (b c d : Slot)

def entry (p : R.M) := entries R.C.metric.toSmoothMetric (R.C.frame p) l

theorem entry_ofFn {q : ℕ} (J : Fin (4+q) → Slot) :
    entry R (List.ofFn J) = R.w q J :=
  funext fun p => Commute.entries_ofFn R.C.metric.toSmoothMetric (R.C.frame p) J

theorem entry_cont (hl : 4 ≤ l.length) : Continuous (entry R l) := by
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨J,rfl⟩ := Commute.word_eq hq
  rw [entry_ofFn]
  exact (R.w_smooth q J).mdifferentiable.continuous

theorem entry_bound (p : R.M) (a : Slot) :
    |entry R (l ++ [a,b,c,d]) p| ≤ Regional.length R (R.W l.length) p := by
  obtain ⟨J,hJ⟩ := Commute.word_eq (l := l ++ [a,b,c,d]) (n := 4+l.length)
    (by simp [Nat.add_comm])
  rw [hJ,entry_ofFn,← R.w_component]
  exact component_bound ..

def multiplier (a : Slot) (p : R.M) := sign a * entry R (l ++ [a,b,c,d]) p

theorem multiplier_cont (a : Slot) :
    Continuous (multiplier R l b c d a) :=
  continuous_const.mul (entry_cont R _ (by simp))

theorem contracted (P : UnitPhase R) (θ : Sphere) (p : R.M) :
    ‖∑ a, R.g p (P.L θ p) (R.C.e a p) • multiplier R l b c d a p‖ ≤
      Regional.length R (R.insertL l.length P θ) p := by
  obtain ⟨J,hJ⟩ := inserted_word l b c d
  rw [Real.norm_eq_abs]
  refine Eq.trans_le (congrArg abs ?_) (component_bound R (R.insertL l.length P θ) p J)
  rw [R.insertL_component]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← entry_ofFn,ofFn_cast,hJ,Basis.dualBasis_apply,R.C.coord,
    multiplier,smul_eq_mul,mul_left_comm,← mul_assoc]
  rfl

variable {cfg : Choices} {s : Setup cfg} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {D : SignedReference s cStar Cext M η}
    (I : Base W F D) {φ : I.cap.R.M → ℝ}
    (Q : UnitRepresentation I.cap.B.phases 2 φ)

theorem angular :
    eLpNorm (directional I φ (multiplier I.cap.R l b c d)) 2 (I.cap.R.dV.restrict I.D) ≤
      ENNReal.ofReal (4*π) * Q.coefficient.budget * I.Gq l.length := by
  have he := atom_bound I Q l.length (C := 1) (multiplier I.cap.R l b c d)
    (fun i θ p _ => (contracted I.cap.R l b c d (I.cap.B.phases i) θ p).trans_eq
      (one_mul _).symm)
    (fun a => (multiplier_cont ..).continuousOn)
  rwa [ENNReal.ofReal_one,one_mul] at he

end Curvature.Registration.Prefix.Source
