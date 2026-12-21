import Curvature.Geometry.Bochner.Norm
import Curvature.Harmonic.CompactBalls
import Curvature.Geometry.Scaling.Jets

/-!
# The constraint contractions on an initial slice

Definition 1.5 (`def:maximal-data`). The direction of the covariant
derivative is the first slot. Raise that slot and contract with the
last tensor slot. This convention computes the divergence before
any use of the symmetry of the second form.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Initial
open Tensor Atlas
open Harmonic (X)

abbrev basis : Basis (Fin 3) ℝ X := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) (k : BilinearField I M)

def trace (p : M) : ℝ :=
  scalarEquiv _ (contract 0 0 ((lower (hg.flat p) 0 1).symm (ofFormField k p)))

def divergence (p : M) : Dual ℝ (TangentSpace I p) :=
  oneFormEquiv _ (contract 0 1 ((lower (hg.flat p) 0 0).symm
    (covariantDerivative basis hg.toSmoothMetric (ofFormField k) p)))

def normSq (p : M) : ℝ := hg.tensorNorm (ofFormField k p) ^ 2

def Constraints : Prop :=
  ∀ p : M, trace hg k p = 0 ∧ divergence hg k p = 0 ∧ hg.scalar p = normSq hg k p

def VacuumConstraints : Prop :=
  ∀ p : M, (∀ v, divergence hg k p v - mvfderiv I (trace hg k) p v = 0) ∧
    hg.scalar p - normSq hg k p + trace hg k p ^ 2 = 0

theorem constraints_iff : Constraints hg k ↔
    (∀ p, trace hg k p = 0) ∧ VacuumConstraints hg k := by
  have deriv (h : ∀ p, trace hg k p = 0) (p : M) : mvfderiv I (trace hg k) p = 0 := by
    rw [show trace hg k = fun _ => 0 from funext h, mvfderiv_const]
  constructor
  · intro h
    have ht := fun p => (h p).1
    refine ⟨ht,fun p => ⟨fun v => ?_,?_⟩⟩
    · simp [deriv ht,(h p).2.1]
    · simp [ht,(h p).2.2]
  · rintro ⟨ht,h⟩ p
    refine ⟨ht p,?_,?_⟩
    · ext v
      simpa [deriv ht] using (h p).1 v
    · simpa [ht,sub_eq_zero] using (h p).2

variable {p : M} {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ (TangentSpace I p))

def inverseGram : Matrix ι ι ℝ := (Matrix.of fun i j => hg.flat p (b i) (b j))⁻¹

theorem trace_components :
    trace hg k p = ∑ i, ∑ j, inverseGram hg b i j * k p (b i) (b j) := by
  letI := tangent_finite I p
  rw [trace, ← scalar_component b _ Fin.elim0 Fin.elim0, contract_components]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [raise_components _ _ (hg.symm p)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [components_eq_evaluate,ofFormField,ofBilinear_apply]
  rfl

theorem divergence_components (i : ι) :
    divergence hg k p (b i) =
      ∑ j, ∑ a, inverseGram hg b j a *
        components b 0 3 (covariantDerivative basis hg.toSmoothMetric (ofFormField k) p)
          (Fin.elim0, ![a,i,j]) := by
  unfold divergence
  rw [← oneForm_component b _ Fin.elim0 (fun _ => i), contract_components]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [raise_components _ _ (hg.symm p)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : Fin.insertNth (α := fun _ => ι) (0 : Fin 3) a
      (Fin.insertNth (α := fun _ => ι) (1 : Fin 2) j (fun _ => i)) = ![a,i,j] := by
    funext l
    fin_cases l <;> rfl
  rw [h]
  rfl

theorem normSq_components :
    normSq hg k p = ∑ i, ∑ j, ∑ a, ∑ c, inverseGram hg b i a * inverseGram hg b j c *
      k p (b i) (b j) * k p (b a) (b c) := by
  letI := tangent_finite I p
  rw [normSq,Bochner.tensorNorm_sq,metricPair_components b _ (hg.symm p)]
  simp only [Bochner.sum_rank_two, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
    Fin.prod_univ_two, components_eq_evaluate,ofFormField,ofBilinear_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  change k p (b i) (b j) * k p (b a) (b c) * (inverseGram hg b i a * inverseGram hg b j c) = _
  ring

end Curvature.Initial
