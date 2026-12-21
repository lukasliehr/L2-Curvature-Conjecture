import Curvature.Hilbert.CovariantProducts.Regular
import Curvature.Hilbert.CovariantProducts.Distribution
import Curvature.Hilbert.Commuted.Product

/-!
# The subset formula for iterated products

Lemma `st:fm006-2:covariant-products`. The identity applies to
any fixed binary contraction expression. The norm-one assertion
uses the smaller class of disjoint cross contractions.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Hilbert
open Tensor
open Harmonic (X)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {r s t : ℕ}
local notation "b₀" => Initial.basis
local notation "Reg" => Tensor.RegularOn b₀ ∞
local notation "D" => Tensor.covariantDerivative b₀ hg.toSmoothMetric
namespace CovariantProducts
open Commuted (Op)
variable {P : Field X M 0 r} {Q : Field X M 0 s}
    (hP : Reg P univ) (hQ : Reg Q univ) {a : ℕ}

theorem derivative_sum {ι : Type*} (S : Finset ι) (T : ι → Field X M 0 t)
    (hT : ∀ i, Reg (T i) univ) :
    Reg (∑ i ∈ S, T i) univ ∧ D (∑ i ∈ S, T i) = ∑ i ∈ S, D (T i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact ⟨Commuted.zero_regular,Commuted.derivative_zero hg⟩
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Commuted.derivative_add hg (hT i) ih.1,ih.2]
    exact ⟨(hT i).add ih.1,rfl⟩

namespace Distribution
variable (d : Distribution r s t a)

def term : Field X M 0 (t+a) :=
  d.op.field hg (hg.covJets hP.coarea d.l) (hg.covJets hQ.coarea d.k)

theorem regular : Reg (d.term hg hP hQ) univ :=
  d.op.regular hg (jets_regular hg hP _) (jets_regular hg hQ _)

theorem derivative : D (d.term hg hP hQ) =
    d.left.term hg hP hQ + d.right.term hg hP hQ := by
  unfold term
  rw [d.op.derivative hg (jets_regular hg hP _) (jets_regular hg hQ _),
    ← hg.covJets_succ,← hg.covJets_succ]
  rfl

end Distribution

theorem words (A : Op r s t) (a : ℕ) :
    hg.covJets (A.regular hg hP hQ).coarea a =
      ∑ w : Fin a → Bool, (distribute A a w).term hg hP hQ := by
  induction a with
  | zero =>
    rw [Fintype.sum_subsingleton _ Fin.elim0]
    rfl
  | succ a ih =>
    rw [hg.covJets_succ,ih,(derivative_sum hg Finset.univ _
      (fun w : Fin a → Bool => (distribute A a w).regular hg hP hQ)).2,
      ← (Fin.consEquiv (fun _ : Fin (a+1) => Bool)).sum_comp,Fintype.sum_prod_type,
      Fintype.sum_bool,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    change _ = (distribute A (a+1) (Fin.cons true w)).term hg hP hQ +
      (distribute A (a+1) (Fin.cons false w)).term hg hP hQ
    rw [distribute_left,distribute_right]
    exact (distribute A a w).derivative hg hP hQ

theorem expansion (A : Op r s t) (a : ℕ) :
    hg.covJets (A.regular hg hP hQ).coarea a =
      ∑ J : Finset (Fin a), (split A J).term hg hP hQ := by
  rw [words,← (subsets a).sum_comp]
  rfl

end CovariantProducts
end Curvature.Hilbert
