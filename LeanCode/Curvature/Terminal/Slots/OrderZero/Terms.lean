import Curvature.Terminal.Slots.OrderZero.Value

/-!
# Weight-two contractions for the three nonzero types

The spatial part has terms g·Ric, tr(Ric)·g·g and k·k. A single
normal uses the first derivative of k. Two normals use Ric and
one contraction of k·k. In all cases a layout sends the paired
coordinates first and the free labels last.
-/

open Module
noncomputable section

namespace Curvature.Terminal.Slots

open Tensor.WeightedContractions

def shuffle {n : ℕ} (f : Fin n → Fin n) (h : ∀ i j, f i = f j → i = j) :
    Equiv.Perm (Fin n) :=
  (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j => h i j,rfl⟩)).symm

def oneRic (c : ℝ) : Term 2 2 := ⟨c,[.R 0],rfl,0,Equiv.refl _⟩
def oneJ (c : ℝ) (σ : Equiv.Perm (Fin 3)) : Term 3 2 := ⟨c,[.J 0],rfl,0,σ⟩
def gRic (c : ℝ) (σ : Equiv.Perm (Fin 4)) : Term 4 2 := ⟨c,[.g,.R 0],rfl,0,σ⟩
def kk (c : ℝ) (σ : Equiv.Perm (Fin 4)) : Term 4 2 := ⟨c,[.k,.k],rfl,0,σ⟩
def trKK (c : ℝ) (σ : Equiv.Perm (Fin 4)) : Term 2 2 := ⟨c,[.k,.k],rfl,1,σ⟩
def trRic (c : ℝ) (σ : Equiv.Perm (Fin 6)) : Term 4 2 := ⟨c,[.R 0,.g,.g],rfl,1,σ⟩

namespace Inputs

variable (A : Inputs)

def ric : Block := Matrix.of fun i j => A (.R 0) ![i,j]
def second : Block := Matrix.of fun i j => A .k ![i,j]
def derivative : ThreeArray Spatial := fun i j k => A (.J 0) ![i,j,k]
def metric : Block := Matrix.of fun i j => A .g ![i,j]

theorem ric_eq (J : Fin 2 → Spatial) : A (.R 0) J = ric A (J 0) (J 1) :=
  congrArg (A (.R 0)) (show J = ![J 0,J 1] by funext i; fin_cases i <;> rfl)

theorem second_eq (J : Fin 2 → Spatial) : A .k J = second A (J 0) (J 1) :=
  congrArg (A .k) (show J = ![J 0,J 1] by funext i; fin_cases i <;> rfl)

theorem derivative_eq (J : Fin 3 → Spatial) : A (.J 0) J = derivative A (J 0) (J 1) (J 2) :=
  congrArg (A (.J 0)) (show J = ![J 0,J 1,J 2] by funext i; fin_cases i <;> rfl)

theorem metric_eq (J : Fin 2 → Spatial) : A .g J = metric A (J 0) (J 1) :=
  congrArg (A .g) (show J = ![J 0,J 1] by funext i; fin_cases i <;> rfl)

end Inputs

open Inputs

variable (A : Inputs) (c : ℝ)

theorem oneRic_eval (J : Fin 2 → Spatial) : evaluate A (oneRic c) J = c * ric A (J 0) (J 1) := by
  simp only [evaluate,oneRic,Term.labels,Fintype.sum_subsingleton _ Fin.elim0,
    factors,mul_one,ric_eq]
  rfl

theorem oneJ_eval (σ : Equiv.Perm (Fin 3)) (J : Fin 3 → Spatial) :
    evaluate A (oneJ c σ) J =
      c * derivative A (J (σ.symm 0)) (J (σ.symm 1)) (J (σ.symm 2)) := by
  simp only [evaluate,oneJ,Term.labels,Fintype.sum_subsingleton _ Fin.elim0,
    factors,mul_one,derivative_eq]
  rfl

theorem gRic_eval (σ : Equiv.Perm (Fin 4)) (J : Fin 4 → Spatial) :
    evaluate A (gRic c σ) J = c * (metric A (J (σ.symm 0)) (J (σ.symm 1)) *
      ric A (J (σ.symm 2)) (J (σ.symm 3))) := by
  simp only [evaluate,gRic,Term.labels,Fintype.sum_subsingleton _ Fin.elim0,
    factors,mul_one,metric_eq,ric_eq]
  rfl

theorem kk_eval (σ : Equiv.Perm (Fin 4)) (J : Fin 4 → Spatial) :
    evaluate A (kk c σ) J = c * (second A (J (σ.symm 0)) (J (σ.symm 1)) *
      second A (J (σ.symm 2)) (J (σ.symm 3))) := by
  simp only [evaluate,kk,Term.labels,Fintype.sum_subsingleton _ Fin.elim0,
    factors,mul_one,second_eq]
  rfl

private theorem sum_one (f : (Fin 1 → Spatial) → ℝ) :
    (∑ J, f J) = ∑ i, f ![i] := by
  rw [DivCurl.sum_tuples_succ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_subsingleton _ Fin.elim0]
  exact congrArg f (by funext j; fin_cases j; rfl)

theorem trKK_eval (σ : Equiv.Perm (Fin 4)) (J : Fin 2 → Spatial) :
    evaluate A (trKK c σ) J = c * ∑ a,
      let I := ![a,a,J 0,J 1]
      second A (I (σ.symm 0)) (I (σ.symm 1)) * second A (I (σ.symm 2)) (I (σ.symm 3)) := by
  simp only [evaluate,trKK,Term.labels,factors,mul_one,second_eq]
  erw [sum_one]
  refine congrArg (c * ·) (Finset.sum_congr rfl fun i _ => ?_)
  have he : fill J 1 (fun _ => (i,i)) = ![i,i,J 0,J 1] := by funext a; fin_cases a <;> rfl
  have hh : (fun a : Fin 1 => (![i] a,![i] a)) = fun _ => (i,i) := by funext a; fin_cases a; rfl
  rw [hh,he]
  rfl

theorem trRic_eval (σ : Equiv.Perm (Fin 6)) (J : Fin 4 → Spatial) :
    evaluate A (trRic c σ) J = c * ∑ a,
      let I := ![a,a,J 0,J 1,J 2,J 3]
      ric A (I (σ.symm 0)) (I (σ.symm 1)) *
        (metric A (I (σ.symm 2)) (I (σ.symm 3)) * metric A (I (σ.symm 4)) (I (σ.symm 5))) := by
  simp only [evaluate,trRic,Term.labels,factors,mul_one,metric_eq,ric_eq]
  erw [sum_one]
  refine congrArg (c * ·) (Finset.sum_congr rfl fun i _ => ?_)
  have he : fill J 1 (fun _ => (i,i)) = ![i,i,J 0,J 1,J 2,J 3] := by funext a; fin_cases a <;> rfl
  have hh : (fun a : Fin 1 => (![i] a,![i] a)) = fun _ => (i,i) := by funext a; fin_cases a; rfl
  rw [hh,he]
  rfl

end Curvature.Terminal.Slots
