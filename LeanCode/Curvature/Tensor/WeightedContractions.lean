import Curvature.Tensor.WeightedContractions.Basic
import Curvature.Tensor.WeightedContractions.Temporal
import Curvature.Introduction.Size

/-!
# Weighted spatial contractions

Definition `st:fd189-1:contractions`. The inputs are the metric, an
arbitrary smooth covariant two-tensor, and their intrinsic jets in the
initial-size convention. Evaluation uses only fibre tensor operations.
The formula for components holds in every spatial basis.

For a split ambient space use `temporal` with the given normal and the
spatial inclusion. `arguments_normal` and `arguments_spatial` describe
the argument of each ambient slot.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Tensor.WeightedContractions
open Harmonic (X)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g k : BilinearField I M} (hg : IsRiemannian I g)
    (hk : Coarea.RegularTensor I Initial.basis ∞ (ofFormField k))

def Factor.value : (a : Factor) → Field X M 0 a.rank
  | .g => ofFormField g
  | .k => ofFormField k
  | .R j => hg.ricciJetTensor j
  | .J j => hg.covJets hk (j+1)

theorem Factor.regular (a : Factor) :
    Coarea.RegularTensor I Initial.basis ∞ (a.value hg hk) := by
  cases a with
  | g => exact (smooth_metric hg.toSmoothMetric Initial.basis).coarea
  | k => exact hk
  | R j => exact hg.regular_ricciJetTensor (chartExtensions_of_smooth contMDiff_id) Initial.basis j
  | J j => exact hg.covJets_regular hk (j+1)

theorem Factor.continuous_length (a : Factor) :
    Continuous fun p => hg.tensorNorm (a.value hg hk p) :=
  hg.continuous_tensorNorm_regular (a.regular hg hk)

theorem Factor.R_succ (j : ℕ) :
    (Factor.R (j+1)).value hg hk =
      covariantDerivative Initial.basis hg.toSmoothMetric ((Factor.R j).value hg hk) :=
  hg.ricciJetTensor_succ Initial.basis j

theorem Factor.J_zero :
    (Factor.J 0).value hg hk =
      covariantDerivative Initial.basis hg.toSmoothMetric (Factor.k.value hg hk) :=
  hg.covJets_succ hk 0

theorem Factor.J_succ (j : ℕ) :
    (Factor.J (j+1)).value hg hk =
      covariantDerivative Initial.basis hg.toSmoothMetric ((Factor.J j).value hg hk) :=
  hg.covJets_succ hk (j+1)

def atPoint (p : M) : Assignment (TangentSpace I p) :=
  fun a => a.value hg hk p

variable {s w : ℕ}

def Term.value (t : Term s w) : Field X M 0 s := fun p =>
  letI := tangent_finite I p
  t.realize (atPoint hg hk p) (hg.flat p)

def Expression.value (e : Expression s w) : Field X M 0 s := fun p =>
  letI := tangent_finite I p
  e.realize (atPoint hg hk p) (hg.flat p)

@[simp] theorem Expression.value_nil :
    value hg hk ([] : Expression s w) = 0 := rfl

theorem Expression.value_cons (t : Term s w) (e : Expression s w) :
    value hg hk (t::e) = t.value hg hk + e.value hg hk := by
  funext p
  simp only [value,Term.value,realize,List.map_cons,List.sum_cons,Pi.add_apply]

theorem Expression.value_sum (e : Expression s w) :
    e.value hg hk = (e.map (Term.value hg hk)).sum := by
  induction e with
  | nil => simp
  | cons t e ih => rw [value_cons,ih,List.map_cons,List.sum_cons]

variable {p : M} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ (TangentSpace I p))

/-- The free indices are in their designated order. For each assignment
of the paired indices, `labels` places both kinds of index into the
original ordered tensor product. -/
theorem Term.value_components (t : Term s w) (J : Fin s → ι) :
    components b 0 s (t.value hg hk p) (Fin.elim0,J) =
      t.coefficient * ∑ P : Fin t.pairs → ι × ι,
        (∏ i, Initial.inverseGram hg b (P i).1 (P i).2) *
          (factorEntries (atPoint hg hk p) b t.factors (t.labels P J)).prod := by
  letI := tangent_finite I p
  exact t.realize_components (atPoint hg hk p) b (hg.flat p) (hg.symm p) J

theorem Expression.value_components (e : Expression s w) (J : Fin s → ι) :
    components b 0 s (e.value hg hk p) (Fin.elim0,J) =
      (e.map fun t => t.coefficient * ∑ P : Fin t.pairs → ι × ι,
        (∏ i, Initial.inverseGram hg b (P i).1 (P i).2) *
          (factorEntries (atPoint hg hk p) b t.factors (t.labels P J)).prod).sum := by
  letI := tangent_finite I p
  rw [value,realize_components]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  exact t.value_components hg hk b J

end Curvature.Tensor.WeightedContractions
