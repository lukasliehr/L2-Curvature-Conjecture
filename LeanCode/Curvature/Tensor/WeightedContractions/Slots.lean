import Curvature.Tensor.Bilinear
import Curvature.Tensor.Metric
import Curvature.Tensor.Components
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Ordered pairs and free positions

For `st:fd189-1:contractions`, a permutation records the two positions
of each pair followed by the free positions in their chosen order.
The inverse permutation puts a tuple of arguments back into the
original slots.
-/

open Module
noncomputable section

namespace Curvature.Tensor.WeightedContractions

/-- After pairing m times, s positions remain free. -/
abbrev pairedRank (m s : ℕ) := s + 2*m

variable {m s t : ℕ} {ι : Type*}

def left (s : ℕ) (j : Fin m) : Fin (pairedRank m s) :=
  ⟨2 * j.val,by unfold pairedRank; omega⟩

def right (s : ℕ) (j : Fin m) : Fin (pairedRank m s) :=
  ⟨2 * j.val + 1,by unfold pairedRank; omega⟩

def free (m : ℕ) (j : Fin s) : Fin (pairedRank m s) :=
  ⟨2 * m + j.val,by unfold pairedRank; omega⟩

/-- Put a pair of labels in each contracted pair, in list order.
The remaining arguments keep their specified order. -/
def fill (J : Fin s → ι) :
    (m : ℕ) → (Fin m → ι × ι) → Fin (pairedRank m s) → ι
  | 0, _ => J
  | m+1, P => Fin.cons (P 0).1 (Fin.cons (P 0).2 (fill J m (Fin.tail P)))

theorem fill_left (J : Fin s → ι) (P : Fin m → ι × ι) (j : Fin m) :
    fill J m P (left s j) = (P j).1 := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    cases j using Fin.cases with
    | zero => simp [fill,show left s (0 : Fin (m+1)) = 0 from rfl]
    | succ j =>
      have he : left s j.succ = (left s j).succ.succ := by
        ext
        simp [left]
        omega
      rw [he,fill,Fin.cons_succ,Fin.cons_succ,ih]
      rfl

theorem fill_right (J : Fin s → ι) (P : Fin m → ι × ι) (j : Fin m) :
    fill J m P (right s j) = (P j).2 := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    cases j using Fin.cases with
    | zero =>
      rw [show right s (0 : Fin (m+1)) = (0 : Fin (pairedRank m s + 1)).succ from rfl,
        fill,Fin.cons_succ,Fin.cons_zero]
    | succ j =>
      have he : right s j.succ = (right s j).succ.succ := by
        ext
        simp [right]
        omega
      rw [he,fill,Fin.cons_succ,Fin.cons_succ,ih]
      rfl

theorem fill_free (J : Fin s → ι) (P : Fin m → ι × ι) (j : Fin s) :
    fill J m P (free m j) = J j := by
  induction m with
  | zero => rw [fill,show free 0 j = j by ext; simp [free]]
  | succ m ih =>
    have he : free (m+1) j = (free m j).succ.succ := by
      ext
      simp [free]
      omega
    rw [he,fill,Fin.cons_succ,Fin.cons_succ,ih]

/-- Every position occurs exactly once in the pair and free lists. -/
def positions (m s : ℕ) :
    (Fin m ⊕ Fin m ⊕ Fin s) ≃ Fin (pairedRank m s) :=
  Equiv.ofBijective (Sum.elim (left s) (Sum.elim (right s) (free m))) (by
    suffices h : Function.Injective
        (Sum.elim (left s) (Sum.elim (right s) (free m)) :
          Fin m ⊕ Fin m ⊕ Fin s → Fin (pairedRank m s)) by
      exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨h,by simp [pairedRank]; omega⟩
    rintro (a|a|a) (b|b|b) he <;>
      simp only [Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq,Sum.inr.injEq] at * <;>
      have hv := congrArg Fin.val he <;>
      simp only [left,right,free] at hv <;> omega)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The order map goes from the new indices to the original slots. -/
def permute (order : Fin s ≃ Fin t) (T : Tensor V 0 t) : Tensor V 0 s :=
  (covariantEquiv V s).symm ((covariantEquiv V t T).domDomCongr order.symm)

theorem permute_apply (order : Fin s ≃ Fin t) (T : Tensor V 0 t) (v : Fin s → V) :
    covariantEquiv V s (permute order T) v = covariantEquiv V t T (v ∘ order.symm) := by
  rw [permute,LinearEquiv.apply_symm_apply]
  rfl

theorem permute_components [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V)
    (order : Fin s ≃ Fin t) (T : Tensor V 0 t) (J : Fin s → ι) :
    components b 0 s (permute order T) (Fin.elim0,J) =
      components b 0 t T (Fin.elim0,J ∘ order.symm) := by
  rw [components_eq_evaluate,components_eq_evaluate,← covariant_apply,← covariant_apply,
    permute_apply]
  rfl

end Curvature.Tensor.WeightedContractions
