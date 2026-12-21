import Curvature.Hilbert.Commuted.Parallel

/-!
# Covariant derivatives of finite tensor sums

The linearity assertions concern smooth tensor fields, since
the total chart derivative is not linear on arbitrary functions.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Hilbert.Commuted
open Tensor Tensor.WeightedContractions
open Harmonic (X)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {r s t u : ℕ} {p : M}
local notation "b" => Initial.basis
local notation "Rg" => Tensor.RegularOn b ∞
local notation "D" => Tensor.covariantDerivative b hg.toSmoothMetric

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


theorem insert_ext {F G : Tensor (TangentSpace I p) 0 (s+1)}
    (h : ∀ i, Tensor.insert 0 (preferred b p i) F = Tensor.insert 0 (preferred b p i) G) :
    F = G := by
  apply (components (preferred b p) _ _).injective
  funext ⟨i,J⟩
  have hh := congrArg (fun T => components (preferred b p) 0 s T (i,Fin.tail J)) (h (J 0))
  simpa only [insert_basis,Fin.cons_self_tail] using hh

theorem derivative_add {F G : Field X M 0 s} (hF : Rg F univ) (hG : Rg G univ) :
    D (F + G) = D F + D G := by
  funext p
  apply insert_ext
  intro i
  rw [Pi.add_apply,map_add,covariantDerivative_insert,covariantDerivative_insert,
    covariantDerivative_insert]
  exact covAlong_add hg.toSmoothMetric (fun q => preferred b q i)
    isOpen_univ (mem_univ p) hF hG

omit [IsManifold I ∞ M] in
theorem zero_regular : Rg (0 : Field X M 0 s) univ := by
  intro χ hχ i j
  refine (contDiffOn_const (c := (0:ℝ))).congr ?_
  intro x _
  simp [inChart]

omit [IsManifold I ∞ M] in
theorem neg_regular {F : Field X M 0 s} (hF : Rg F univ) : Rg (-F) univ := by
  intro χ hχ i j
  refine (hF χ hχ i j).neg.congr ?_
  intro x _
  simp [inChart]

theorem derivative_zero : D (0 : Field X M 0 s) = 0 := by
  have h := derivative_add hg (s := s) zero_regular zero_regular
  rw [add_zero] at h
  exact add_left_cancel (show D (0 : Field X M 0 s) + D 0 = D 0 + 0 from h.symm.trans
    (add_zero _).symm)

theorem derivative_neg {F : Field X M 0 s} (hF : Rg F univ) : D (-F) = -D F := by
  apply eq_neg_of_add_eq_zero_right
  rw [← derivative_add hg hF (neg_regular hF),add_neg_cancel,derivative_zero hg]

theorem derivative_sub {F G : Field X M 0 s} (hF : Rg F univ) (hG : Rg G univ) :
    D (F - G) = D F - D G := by
  rw [sub_eq_add_neg,derivative_add hg hF (neg_regular hG),derivative_neg hg hG,sub_eq_add_neg]

variable {ι : Type*} (q : ι → Field X M 0 s) (h : ∀ i, Rg (q i) univ)
include h

omit [IsManifold I ∞ M] in
theorem sum_regular (l : List ι) : Rg (l.map q).sum univ := by
  induction l with
  | nil => exact zero_regular
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons]
    exact (h i).add ih

theorem derivative_sum (l : List ι) :
    D (l.map q).sum = (l.map (fun i => D (q i))).sum := by
  induction l with
  | nil => exact derivative_zero hg
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,derivative_add hg
      (h i) (sum_regular q h l),ih]

end Curvature.Hilbert.Commuted
