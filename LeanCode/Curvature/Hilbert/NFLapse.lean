import Curvature.Hilbert.NFLapse.Induction

/-!
# Spatial lapse bounds before constructing ball charts

Lemma `st:fd006-1:nf-lapse`. The two bounds use the packets at
orders `j` and `j+2` respectively. The numerical recursion and
its monotonicity are in `NFLapse.Constants`.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X volumeMeasure)
open Hilbert
open Tensor (Field RegularOn covariantDerivative)
local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

namespace Family
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}
    [MeasurableSpace M] [BorelSpace M] {A : Atlas M N} {a b base : ℝ} (F : Family A a b base)
    (t : ℝ) (ht : t ∈ Icc a b)
local notation "μ" => volumeMeasure (F.metric t ht)

open Commuted (jet)
variable {j : ℕ}

theorem n_point (hj : 1 ≤ j) (x : M) :
    (F.metric t ht).tensorNorm (jet (F.metric t ht) (F.n t) j x) ≤
      lapseSup F.S (F.Q (j+2)) j := by
  have hh := F.tensor_sup t ht
    (Commuted.jet_regular (F.metric t ht) (F.n_smooth t ht) j) (F.n_two_finite t ht hj)
    (F.n_two_finite t ht (by omega : 1 ≤ j+1)) (F.n_two_finite t ht (by omega : 1 ≤ j+2)) x
  have h₁ := F.n_two_le t ht (show 1 ≤ j+1 by omega) (show j+1 ≤ j+2 by omega)
  have h₂ := F.n_two t ht (show 1 ≤ j+2 by omega)
  apply (ENNReal.ofReal_le_ofReal_iff (lapseSup_nonneg F.S_nonneg (F.Q_nonneg _) j)).mp
  have ha := F.S_nonneg
  have hb (m) := lapseTwo_nonneg F.S (F.Q_nonneg (j+2)) m
  rw [lapseSup,ENNReal.ofReal_add (mul_nonneg ha (hb _)) (mul_nonneg (by positivity) (hb _)),
    ENNReal.ofReal_mul ha,ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * F.S^2)]
  exact hh.trans (add_le_add (mul_le_mul_right h₁ _) (mul_le_mul_right h₂ _))

theorem n_infty (hj : 1 ≤ j) :
    eLpNorm (fun x => (F.metric t ht).tensorNorm (jet (F.metric t ht) (F.n t) j x)) ⊤ μ ≤
      ENNReal.ofReal (lapseSup F.S (F.Q (j+2)) j) := by
  apply eLpNormEssSup_le_of_ae_enorm_bound
  filter_upwards with x
  rw [Real.enorm_of_nonneg (show 0 ≤
    (F.metric t ht).tensorNorm (jet (F.metric t ht) (F.n t) j x) from Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (F.n_point t ht hj x)

theorem nf_lapse (hj : 1 ≤ j) :
    (F.metric t ht).tensorL2 (jet (F.metric t ht) (F.n t) j) ≤
      ENNReal.ofReal (lapseTwo F.S (F.Q j) j) ∧
    eLpNorm (fun x => (F.metric t ht).tensorNorm (jet (F.metric t ht) (F.n t) j x)) ⊤ μ ≤
      ENNReal.ofReal (lapseSup F.S (F.Q (j+2)) j) ∧
    eLpNorm ((F.metric t ht).differentialNorm (F.n t)) 2 μ ≤
      (F.metric t ht).tensorL2 (Tensor.ofFormField (F.k t)) ∧
    (F.metric t ht).tensorL2 (Tensor.ofFormField (F.k t)) ≤ ENNReal.ofReal (F.Q 0) ∧
    eLpNorm (F.u t) 6 μ ≤ ENNReal.ofReal F.S *
      (F.metric t ht).tensorL2 (Tensor.ofFormField (F.k t)) :=
  ⟨F.n_two t ht hj,F.n_infty t ht hj,F.dn_two t ht,F.k_two t ht 0,F.u_six t ht⟩

end Family
end Curvature.ClassicalLapse
