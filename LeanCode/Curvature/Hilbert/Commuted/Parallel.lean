import Curvature.Hilbert.Commuted.Op
import Curvature.Introduction.Size.Jets

/-!
# Parallelism of permutations and metric traces

For Lemma 6.26 it is convenient to formulate the product rule
along an arbitrary vector field. At the evaluation point the
frame used for the permutation has zero covariant derivative.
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

local instance tangent (p : M) : FiniteDimensional ℝ (TangentSpace I p) :=
  tangent_finite I p

def reindex (e : Fin s ≃ Fin t) (F : Field X M 0 s) : Field X M 0 t :=
  fun p => permute e.symm (F p)

def trace (F : Field X M 0 (s+1+1)) : Field X M 0 s :=
  fun p => tracePair (hg.flat p) (F p)

theorem reindex_regular (e : Fin s ≃ Fin t) {F : Field X M 0 s} (hF : Rg F univ) :
    Rg (reindex e F) univ := by
  intro χ hχ i j
  rw [Subsingleton.elim i Fin.elim0]
  refine (hF χ hχ Fin.elim0 (j ∘ e)).congr ?_
  intro x hx
  obtain ⟨y,hy,rfl⟩ := χ.surjOn hx.1
  rw [inChart_apply b hχ hy,inChart_apply b hχ hy,reindex,permute_components,Equiv.symm_symm]

theorem trace_regular {F : Field X M 0 (s+1+1)} (hF : Rg F univ) :
    Rg (trace hg F) univ :=
  (hg.toSmoothMetric.smooth_raiseSlot b 0 (0 : Fin (s+1)).succ hF).contract 0 0

theorem cov_reindex (e : Fin s ≃ Fin t) {F : Field X M 0 s} (hF : Rg F univ)
    (V : TangentField X M) (p : M) :
    covAlong b hg.toSmoothMetric V (reindex e F) p =
      permute e.symm (covAlong b hg.toSmoothMetric V F p) := by
  apply (components (preferred b p) 0 t).injective
  funext ij
  obtain ⟨i,j⟩ := ij
  rw [Subsingleton.elim i Fin.elim0,permute_components,Equiv.symm_symm]
  refine (moving_derivative hg.toSmoothMetric V isOpen_univ (mem_univ p)
    (reindex_regular e hF) Fin.elim0 j).unique ((moving_derivative hg.toSmoothMetric V
      isOpen_univ (mem_univ p) hF Fin.elim0 (j ∘ e)).congr_of_eventuallyEq ?_)
  filter_upwards [moving_basis b g V isOpen_univ (mem_univ p)] with τ hτ
  obtain ⟨q,_,B,_,he⟩ := hτ
  rw [he,he,reindex,permute_components,Equiv.symm_symm]

theorem cov_trace {F : Field X M 0 (s+1+1)} (hF : Rg F univ)
    (V : TangentField X M) (p : M) :
    covAlong b hg.toSmoothMetric V (trace hg F) p =
      tracePair (hg.flat p) (covAlong b hg.toSmoothMetric V F p) := by
  have ha := hg.toSmoothMetric.smooth_raiseSlot b 0 (0 : Fin (s+1)).succ hF
  exact (covAlong_contract hg.toSmoothMetric V isOpen_univ (mem_univ p) ha 0 0).trans
    (congrArg (contract 0 0) (covAlong_raiseSlot hg.toSmoothMetric V isOpen_univ
      (mem_univ p) hF 0 (0 : Fin (s+1)).succ))

end Curvature.Hilbert.Commuted
