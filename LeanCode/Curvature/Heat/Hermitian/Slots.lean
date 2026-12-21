import Curvature.Heat.Hermitian.Hom

/-!
# Orthonormal slots of a bundle-valued covector

For `st:fm039-1:closed-gradient-form`, linear maps on real tangent
spaces carry a complex scalar action through their target. The sum
defining their Hilbert–Schmidt product is independent of the frame,
also when either space has dimension zero.
-/

open Filter MeasureTheory Bundle Module Set
open scoped Bundle InnerProductSpace

noncomputable section

namespace Curvature.Heat.Hermitian

open Hilbert.Sections

section Fibre

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Expand the first map in one basis, exchange two finite sums, then
reassemble the second map in the other basis. -/
theorem sum_pair_independent (e : OrthonormalBasis ι ℝ V) (b : OrthonormalBasis κ ℝ V)
    (Z W' : V →L[ℝ] W) :
    ∑ i, ⟪Z (e i), W' (e i)⟫_ℂ = ∑ j, ⟪Z (b j), W' (b j)⟫_ℂ := by
  calc
    _ = ∑ i, ∑ j, ⟪b j, e i⟫_ℝ • ⟪Z (b j), W' (e i)⟫_ℂ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => lhs; rw [← b.sum_repr' (e i)]
      simp only [map_sum, map_smul, sum_inner, inner_smul_left_eq_smul]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_rhs => rhs; rw [← e.sum_repr' (b j)]
      simp only [map_sum, map_smul, inner_sum, inner_smul_right_eq_smul, real_inner_comm (b j)]

theorem sum_norm_sq_independent (e : OrthonormalBasis ι ℝ V) (b : OrthonormalBasis κ ℝ V)
    (Z : V →L[ℝ] W) :
    ∑ i, ‖Z (e i)‖ ^ 2 = ∑ j, ‖Z (b j)‖ ^ 2 := by
  simpa only [map_sum, inner_self_eq_norm_sq] using
    congrArg (RCLike.re (K := ℂ)) (sum_pair_independent e b Z Z)

end Fibre

variable {M E A : Type*} [TopologicalSpace M] {T P : M → Type*}
    [TopologicalSpace (TotalSpace E T)] [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [∀ x, NormedAddCommGroup (P x)]
    [∀ x, InnerProductSpace ℂ (P x)] {d : ℕ} (U : Frame E T d)

/-- Sections of the actual real hom bundle, with complex target. -/
abbrev Form (T P : M → Type*) [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [∀ x, NormedAddCommGroup (P x)]
    [∀ x, InnerProductSpace ℂ (P x)] := ∀ x, T x →L[ℝ] P x

/-- Apply the covector to one element of the measured frame. -/
def slot (Z : Form T P) (i : Fin d) (x : M) : P x := Z x (basis U x i)

/-- Reconstruct the covector from its slots, pointwise. -/
def assemble (s : Fin d → ∀ x, P x) : Form T P := fun x =>
  ∑ i, ((EuclideanSpace.proj i : Model d →L[ℝ] ℝ).comp
    (U.iso x).toContinuousLinearEquiv.toContinuousLinearMap).smulRight (s i x)

theorem assemble_apply (s : Fin d → ∀ x, P x) (x : M) (v : T x) :
    assemble U s x v = ∑ i, (basis U x).repr v i • s i x := by
  rw [assemble, sum_apply]
  rfl

@[simp] theorem slot_assemble (s : Fin d → ∀ x, P x) : slot U (assemble U s) = s := by
  funext i x
  rw [slot, assemble_apply, OrthonormalBasis.repr_self]
  simp

@[simp] theorem assemble_slot (Z : Form T P) : assemble U (slot U Z) = Z := by
  funext x
  ext v
  rw [assemble_apply]
  simp only [slot, ← map_smul, ← map_sum, OrthonormalBasis.sum_repr]

/-- The measured slots form an honest linear equivalence at the representative level. -/
def slots : Form T P ≃ₗ[ℂ] (Fin d → ∀ x, P x) where
  toFun := slot U
  invFun := assemble U
  left_inv := assemble_slot U
  right_inv := slot_assemble U
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem form_ext {Z W : Form T P} (x : M) (h : ∀ i, slot U Z i x = slot U W i x) :
    Z x = W x := by
  have he : assemble U (slot U Z) x = assemble U (slot U W) x := by
    ext v
    rw [assemble_apply, assemble_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [h i]
  rwa [assemble_slot, assemble_slot] at he

/-- The first-linear Hilbert–Schmidt pairing and the corresponding length. -/
def formPair (Z W : Form T P) (x : M) : ℂ := ∑ i, ⟪slot U W i x, slot U Z i x⟫_ℂ

def formNorm (Z : Form T P) (x : M) : ℝ :=
  ‖(WithLp.toLp 2 fun i => ‖slot U Z i x‖ : Model d)‖

theorem formPair_eq {ι : Type*} [Fintype ι] (Z W : Form T P) (x : M)
    (e : OrthonormalBasis ι ℝ (T x)) :
    formPair U Z W x = ∑ i, ⟪W x (e i),Z x (e i)⟫_ℂ :=
  sum_pair_independent (basis U x) e (W x) (Z x)

theorem formNorm_sq {ι : Type*} [Fintype ι] (Z : Form T P) (x : M)
    (e : OrthonormalBasis ι ℝ (T x)) :
    formNorm U Z x ^ 2 = ∑ i, ‖Z x (e i)‖ ^ 2 := by
  rw [formNorm, EuclideanSpace.real_norm_sq_eq]
  exact sum_norm_sq_independent (basis U x) e (Z x)

theorem formPair_self (Z : Form T P) (x : M) :
    formPair U Z Z x = (↑(formNorm U Z x ^ 2) : ℂ) := by
  rw [formPair_eq U Z Z x (basis U x), formNorm_sq U Z x (basis U x), Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K _

theorem slot_norm_le (Z : Form T P) (i : Fin d) (x : M) :
    ‖slot U Z i x‖ ≤ formNorm U Z x := by
  have h := PiLp.norm_apply_le (WithLp.toLp 2 (fun j => ‖slot U Z j x‖) : Model d) i
  exact (norm_norm _).symm.le.trans h

end Curvature.Heat.Hermitian
