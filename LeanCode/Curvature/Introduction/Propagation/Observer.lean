import Curvature.Introduction.Propagation.Normal

/-!
# Observer integrals on a full time fibre

Lemma 1.16 (st:ff001-1:observer). In the contraction the metric
acts on all 4+j ordered ambient slots. No integrability condition
is needed for the square or finite-sum identities.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature
open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion)

local notation "S" => 𝓘(ℝ,X)

namespace Temporal.Space
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} {J : Time.Domain}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Space I g J t)

variable (s : J) (j : ℕ)

def observerQ (p : Leaf J t s) : ℝ :=
  h.slab.metric.observerSquared (h.slab.unit p.val) (h.curvatureJet s j p)

section
omit [∀ s : J, IsManifold S ∞ (Leaf J t s)]

theorem observerQ_nonneg (p : Leaf J t s) : 0 ≤ h.observerQ s j p :=
  h.slab.metric.observerSquared_nonneg _ _

theorem observerQ_eq (p : Leaf J t s) :
    h.observerQ s j p = h.observerLength s (h.curvatureJet s j) p ^ 2 :=
  (h.slab.metric.observerNorm_sq _ _).symm

theorem observerQ_contract (p : Leaf J t s) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ (TangentSpace I p.val)) :
    h.observerQ s j p = h.slab.metric.observerSq j (normal I g t p.val) b :=
  (h.observerQ_eq s j p).trans (h.observerJet_sq s j p b)

end

theorem observerQ_smooth : ContMDiff S 𝓘(ℝ,ℝ) ∞ (h.observerQ s j) := by
  simp_rw [funext (h.observerQ_eq s j)]
  exact h.smooth_observerJet_sq s j

variable [MeasurableSpace M] [BorelSpace M]

theorem observerQ_measurable : Measurable (h.observerQ s j) :=
  (h.observerQ_smooth s j).continuous.measurable

theorem observerQ_borel : Measurable (fun p => ENNReal.ofReal (h.observerQ s j p)) :=
  (h.observerQ_measurable s j).ennreal_ofReal

variable [SecondCountableTopology M]

theorem observerSize_integral :
    h.observerSize s j =
      (∫⁻ p, ENNReal.ofReal (h.observerQ s j p) ∂h.volume s) ^ (1/2:ℝ) := by
  simp_rw [h.observerQ_eq]
  exact h.observerSize_formula s j

theorem observerSize_sq :
    h.observerSize s j ^ 2 = ∫⁻ p, ENNReal.ofReal (h.observerQ s j p) ∂h.volume s := by
  rw [h.observerSize_integral,← ENNReal.rpow_two,one_div,ENNReal.rpow_inv_rpow two_ne_zero]

theorem H_integral (m : ℕ) :
    h.H s m = ∑ j ∈ Finset.range (m+1),
      (∫⁻ p, ENNReal.ofReal (h.observerQ s j p) ∂h.volume s) ^ (1/2:ℝ) :=
  Finset.sum_congr rfl fun j _ => h.observerSize_integral s j

theorem H_integral_zero :
    h.H s 0 = (∫⁻ p, ENNReal.ofReal (h.observerQ s 0 p) ∂h.volume s) ^ (1/2:ℝ) :=
  (h.H_zero s).trans (h.observerSize_integral s 0)

end Temporal.Space
end Curvature
