import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Determinant
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Finite-dimensional background for the Bel–Robinson tensor

Remark 19.2 (`st:fm021-1:background`). Array lengths count all
ordered entries. Permutation induction includes the one-element
type, and the basis extension preserves the actual vectors.
-/

open Filter Set Module
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Bel.Background

section Arrays

variable {ι : Type*}

theorem euclidean [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ i, (x i)^2 ∧ ‖x+y‖ ≤ ‖x‖ + ‖y‖ :=
  ⟨EuclideanSpace.real_norm_sq_eq x,norm_add_le x y⟩

theorem schwarz (s : Finset ι) (x y : ι → ℝ) :
    (∑ i ∈ s, x i * y i)^2 ≤ (∑ i ∈ s, x i^2) * ∑ i ∈ s, y i^2 :=
  Finset.sum_mul_sq_le_sq_mul_sq s x y

theorem roots (r : ℝ) :
    0 ≤ Real.sqrt r ∧ (0 ≤ r → Real.sqrt r ^ 2 = r) ∧
      ∀ u, r ≤ u → Real.sqrt r ≤ Real.sqrt u :=
  ⟨Real.sqrt_nonneg r,Real.sq_sqrt,fun _ => Real.sqrt_le_sqrt⟩

end Arrays

section Alternation

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]

theorem determinants (A B : Matrix ι ι ℝ) (d : ι → ℝ) :
    A.det = (∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℤ) * ∏ i, A (σ i) i) ∧
    (A*B).det = A.det * B.det ∧ A.transpose.det = A.det ∧
    (Matrix.diagonal d).det = ∏ i, d i :=
  ⟨Matrix.det_apply' A,Matrix.det_mul A B,Matrix.det_transpose A,Matrix.det_diagonal⟩

theorem gram_det (G A : Matrix ι ι ℝ) :
    (A.transpose * G * A).det = A.det ^ 2 * G.det := by
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  ring

theorem alternating (b : Basis ι ℝ V) (A : AlternatingMap ℝ V ℝ ι) :
    A = A b • b.det ∧ ∀ (v : ι → V) (σ : Equiv.Perm ι),
      A (v ∘ σ) = Equiv.Perm.sign σ • A v :=
  ⟨AlternatingMap.eq_smul_basis_det b A,A.map_perm⟩

end Alternation

section Permutations

theorem adjacent_generate (n : ℕ) :
    Submonoid.closure (range fun i : Fin n => Equiv.swap i.castSucc i.succ) = ⊤ :=
  Equiv.Perm.mclosure_swap_castSucc_succ n

theorem adjacent_induction {n : ℕ} (P : Equiv.Perm (Fin (n+1)) → Prop)
    (id : P 1) (swap : ∀ i : Fin n, P (Equiv.swap i.castSucc i.succ))
    (mul : ∀ σ τ, P σ → P τ → P (σ*τ)) (σ : Equiv.Perm (Fin (n+1))) : P σ := by
  have hh : σ ∈ Submonoid.closure (range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
    rw [adjacent_generate]
    exact Submonoid.mem_top _
  refine Submonoid.closure_induction (motive := fun τ _ => P τ) ?_ id
    (fun τ ρ _ _ => mul τ ρ) hh
  rintro _ ⟨i,rfl⟩
  exact swap i

theorem adjacent_sign {n : ℕ} (i : Fin n) :
    Equiv.Perm.sign (Equiv.swap i.castSucc i.succ) = -1 :=
  Equiv.Perm.sign_swap (by
    intro h
    have he : i.val = i.val + 1 := congrArg Fin.val h
    omega)

theorem sign_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (σ τ : Equiv.Perm ι) :
    Equiv.Perm.sign (σ*τ) = Equiv.Perm.sign σ * Equiv.Perm.sign τ :=
  Equiv.Perm.sign_mul σ τ

end Permutations

section Connected

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S A : Set X} {p : X}

theorem constant_sign {f : X → ℝ} (hs : IsPreconnected S) (hf : ContinuousOn f S)
    (hz : ∀ x ∈ S, f x ≠ 0) : (∀ x ∈ S, 0 < f x) ∨ ∀ x ∈ S, f x < 0 :=
  hs.mapsTo_Ioi_or_Iio hf hz

theorem component (A : Set X) (p : X) :
    IsPreconnected (connectedComponentIn A p) ∧
      ∀ S, IsPreconnected S → p ∈ S → S ⊆ A → S ⊆ connectedComponentIn A p :=
  ⟨isPreconnected_connectedComponentIn,fun _ hs => hs.subset_connectedComponentIn⟩

theorem connected_image {f : X → Y} (hs : IsConnected S) (hf : ContinuousOn f S) :
    IsConnected (f '' S) := hs.image f hf

theorem positive_ray : IsConnected (Ioi (0:ℝ)) := isConnected_Ioi

end Connected

theorem extend_orthonormal {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {S : Set V} (hs : Orthonormal ℝ ((↑) : S → V)) :
    ∃ (U : Finset V) (b : OrthonormalBasis U ℝ V), S ⊆ U ∧ ⇑b = ((↑) : U → V) :=
  hs.exists_orthonormalBasis_extension

theorem root_smooth {m : ℕ∞ω} {r : ℝ} (h : r ≠ 0) : ContDiffAt ℝ m Real.sqrt r :=
  Real.contDiffAt_sqrt h

theorem positive_root {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m : ℕ∞ω} {f : V → ℝ} {x : V} (hf : ContDiffAt ℝ m f x) (h : 0 < f x) :
    ContDiffAt ℝ m (fun y => Real.sqrt (f y)) x :=
  (root_smooth h.ne').comp x hf

end Curvature.Bel.Background
