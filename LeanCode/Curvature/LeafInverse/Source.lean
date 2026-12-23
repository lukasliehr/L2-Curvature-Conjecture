import Curvature.LeafInverse.Energy
import Curvature.LeafInverse.Rotation

/-!
# Coordinate form of the leaf equation

For `st:fd172-1:coordinate-source`. Compact smooth tests on the leaf and in the global chart
correspond under composition with the chart. The volume formula turns the leaf test identity into
`div(G Du) = h + div B` with `G = ρ g⁻¹`, `h = ρ(f - σ ∑ c_i F_i)` and `B^a = ρ ∑ e_i^a F_i`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Matrix Topology
noncomputable section

namespace Curvature.LeafInverse
open Green (Covector pair sharp)
open Harmonic (X volumeMeasure)
open MetricWeights (Comparable matrix weight)
open GlobalChart (metric)
open ReferenceLapse (push pair_chart)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] {g : BilinearField I M}
    (z : Diffeomorph I I M X ∞)

/-- The flux `G Du` in the chart, where `G = ρ g⁻¹` and `Du` are the components of `q`. -/
def flux (g : BilinearField I M) (q : Covector M) (y : X) : X :=
  euclideanOperator (weight (metric g z) y • (matrix (metric g z) y)⁻¹) (coords z q y)

/-- The source `B^a = ρ ∑ e_i^a F_i` in the chart. -/
def fieldSource (F : Frame g) (B : M → X) (y : X) : X :=
  weight (metric g z) y • ∑ i, B (z.symm y) i • push z (fun x => F.e x i) y

variable [IsManifold I ∞ M] (F : Frame g) (hg : IsRiemannian I g) (σ : ℝ)

/-- The source `h = ρ (f - σ ∑ c_i F_i)` in the chart. -/
def scalarSource (f : M → ℝ) (B : M → X) (y : X) : ℝ :=
  weight (metric g z) y *
    (f (z.symm y) - σ * ∑ i, F.trace hg i (z.symm y) * B (z.symm y) i)

omit [IsManifold I ∞ M] in
theorem push_sum (B : M → X) (y : X) :
    push z (fun x => ∑ i, B x i • F.e x i) y =
      ∑ i, B (z.symm y) i • push z (fun x => F.e x i) y := by
  let D : TangentSpace I (z.symm y) →L[ℝ] X := mfderiv I I z (z.symm y)
  change D (∑ i, B (z.symm y) i • F.e (z.symm y) i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  rfl

include hg in
theorem flux_eq (q : Covector M) (y : X) :
    flux z g q y = weight (metric g z) y • push z (sharp g q) y := by
  ext i
  rw [flux,euclideanOperator_apply,Matrix.smul_mulVec,← push_sharp z hg q y]
  rfl

omit [IsManifold I ∞ M] in
/-- The action of a field on a test, with the density of the chart. -/
theorem action_chart (V : ∀ x : M, TangentSpace I x) {ψ : X → ℝ} (hψ : ContDiff ℝ ∞ ψ) (y : X) :
    weight (metric g z) y * mvfderiv I (ψ ∘ z) (z.symm y) (V (z.symm y)) =
      ∑ a, (weight (metric g z) y • push z V y) a * Elliptic.CZ.D a ψ y := by
  rw [ReferenceLapse.sum_coordinates,map_smul,ReferenceLapse.push_action z V hψ,
    z.apply_symm_apply,smul_eq_mul]

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The leaf equation `Δ_g u = f + div_g(∑ F_i e_i) - σ ∑ F_i div_g e_i` for the weak
differential `q` of `u`, tested with all compact smooth functions. -/
def LeafEquation (q : Covector M) (f : M → ℝ) (B : M → X) : Prop :=
  ∀ φ : M → ℝ, Green.Test univ ∞ φ →
    ∫ x, pair g q (mvfderiv I φ) x ∂volumeMeasure hg =
      -(∫ x, (f x - σ * ∑ i, F.trace hg i x * B x i) * φ x ∂volumeMeasure hg) +
        ∫ x, ∑ i, B x i * mvfderiv I φ x (F.e x i) ∂volumeMeasure hg

/-- Without frame input the identity is the weak Poisson equation. -/
theorem leafEquation_scalar (q : Covector M) (f : M → ℝ) :
    LeafEquation F hg σ q f 0 ↔ ∀ φ : M → ℝ, Green.Test univ ∞ φ →
      ∫ x, pair g q (mvfderiv I φ) x ∂volumeMeasure hg =
        -∫ x, f x * φ x ∂volumeMeasure hg := by
  simp only [LeafEquation,Pi.zero_apply,PiLp.zero_apply,mul_zero,zero_mul,Finset.sum_const_zero,
    sub_zero,integral_zero,add_zero]

/-- The distribution equation `div(G Du) = h + div B` on `ℝ³`. -/
def ChartEquation (q : Covector M) (f : M → ℝ) (B : M → X) : Prop :=
  ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    Elliptic.Flat.pair (flux z g q) ψ =
      -(∫ y, scalarSource z F hg σ f B y * ψ y) + Elliptic.Flat.pair (fieldSource z F B) ψ

omit F in
/-- The volume formula in the chart. -/
theorem integral_chart (f : M → ℝ) :
    ∫ x, f x ∂volumeMeasure hg = ∫ y, weight (metric g z) y * f (z.symm y) := by
  have hm := (GlobalChart.measurePreserving z hg).integral_comp z.toHomeomorph.measurableEmbedding
    fun y => f (z.symm y)
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (hm.trans ?_)
  · exact congrArg f (z.symm_apply_apply x).symm
  · rw [integral_withDensity_eq_integral_toReal_smul (MetricWeights.weight_continuous
      (GlobalChart.riemannian z hg)).measurable.ennreal_ofReal
      (.of_forall fun x => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have hr : (ENNReal.ofReal (weight (metric g z) y)).toReal = weight (metric g z) y :=
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)
    dsimp only
    rw [hr,smul_eq_mul]

omit F in
/-- Integrability in the chart with the density. -/
theorem integrable_chart (f : M → ℝ) : Integrable f (volumeMeasure hg) ↔
    Integrable (fun y => weight (metric g z) y * f (z.symm y)) volume := by
  have hm := (GlobalChart.measurePreserving z hg).integrable_comp_emb
    z.toHomeomorph.measurableEmbedding (g := fun y => f (z.symm y))
  have hc : (fun y => f (z.symm y)) ∘ z = f := funext fun x => congrArg f (z.symm_apply_apply x)
  rw [hc] at hm
  refine hm.trans ((integrable_withDensity_iff_integrable_smul' (MetricWeights.weight_continuous
    (GlobalChart.riemannian z hg)).measurable.ennreal_ofReal
    (.of_forall fun x => ENNReal.ofReal_lt_top)).trans (iff_of_eq (congrArg (Integrable · volume)
      (funext fun y => ?_))))
  exact congrArg (· • f (z.symm y)) (ENNReal.toReal_ofReal (Real.sqrt_nonneg _))

/-- The terms of the two test identities are integrable at the same time. -/
theorem test_integrable (q : Covector M) (f : M → ℝ) (B : M → X) {ψ : X → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) :
    (Integrable (pair g q (mvfderiv I (ψ ∘ z))) (volumeMeasure hg) ↔
      Integrable (fun y => ∑ a, flux z g q y a * Elliptic.CZ.D a ψ y) volume) ∧
    (Integrable (fun x => (f x - σ * ∑ i, F.trace hg i x * B x i) * (ψ ∘ z) x)
        (volumeMeasure hg) ↔
      Integrable (fun y => scalarSource z F hg σ f B y * ψ y) volume) ∧
    (Integrable (fun x => ∑ i, B x i * mvfderiv I (ψ ∘ z) x (F.e x i)) (volumeMeasure hg) ↔
      Integrable (fun y => ∑ a, fieldSource z F B y a * Elliptic.CZ.D a ψ y) volume) := by
  refine ⟨(integrable_chart z hg _).trans (iff_of_eq (congrArg (Integrable · volume)
      (funext fun y => ?_))),
    (integrable_chart z hg _).trans (iff_of_eq (congrArg (Integrable · volume)
      (funext fun y => ?_))),
    (integrable_chart z hg _).trans (iff_of_eq (congrArg (Integrable · volume)
      (funext fun y => ?_)))⟩
  · rw [flux_eq z hg q y,← action_chart z (sharp g q) hψ y,Green.pair_symm hg]
    rfl
  · dsimp only [Function.comp_apply,scalarSource]
    rw [z.apply_symm_apply,mul_assoc]
  · rw [fieldSource,← push_sum,← action_chart z (fun x => ∑ i, B x i • F.e x i) hψ y,map_sum]
    simp only [map_smul,smul_eq_mul]

/-- The two test identities agree for corresponding tests. -/
theorem test_iff (q : Covector M) (f : M → ℝ) (B : M → X) {ψ : X → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    (∫ x, pair g q (mvfderiv I (ψ ∘ z)) x ∂volumeMeasure hg =
      -(∫ x, (f x - σ * ∑ i, F.trace hg i x * B x i) * (ψ ∘ z) x ∂volumeMeasure hg) +
        ∫ x, ∑ i, B x i * mvfderiv I (ψ ∘ z) x (F.e x i) ∂volumeMeasure hg) ↔
    Elliptic.Flat.pair (flux z g q) ψ =
      -(∫ y, scalarSource z F hg σ f B y * ψ y) + Elliptic.Flat.pair (fieldSource z F B) ψ := by
  have h₁ : ∫ x, pair g q (mvfderiv I (ψ ∘ z)) x ∂volumeMeasure hg =
      Elliptic.Flat.pair (flux z g q) ψ := by
    rw [show flux z g q = _ from funext (flux_eq z hg q),pair_chart z (sharp g q) hg hψ]
    exact integral_congr_ae (.of_forall fun x => Green.pair_symm hg _ _ x)
  have h₂ : ∫ x, (f x - σ * ∑ i, F.trace hg i x * B x i) * (ψ ∘ z) x ∂volumeMeasure hg =
      ∫ y, scalarSource z F hg σ f B y * ψ y := by
    rw [integral_chart z hg]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only [Function.comp_apply,scalarSource]
    rw [z.apply_symm_apply,mul_assoc]
  have h₃ : ∫ x, ∑ i, B x i * mvfderiv I (ψ ∘ z) x (F.e x i) ∂volumeMeasure hg =
      Elliptic.Flat.pair (fieldSource z F B) ψ := by
    have h := pair_chart z (fun x => ∑ i, B x i • F.e x i) hg hψ
    simp only [push_sum] at h
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) h.symm
    dsimp only
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul]
  rw [h₁,h₂,h₃]

omit [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
/-- Every test on the leaf comes from a test in the chart. -/
theorem test_symm {φ : M → ℝ} (hφ : Green.Test univ ∞ φ) :
    ∃ ψ : X → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ψ ∘ z = φ :=
  ⟨φ ∘ z.symm,contMDiff_iff_contDiff.mp ((contMDiffOn_univ.mp hφ.1).comp z.symm.contMDiff),
    (hφ.2.comp_homeomorph (Homeomorph.Set.univ M).symm).comp_homeomorph z.symm.toHomeomorph,
    funext fun x => congrArg φ (z.symm_apply_apply x)⟩

/-- The leaf test identity is the distribution equation `div(G Du) = h + div B` in the chart. -/
theorem leafEquation_iff (q : Covector M) (f : M → ℝ) (B : M → X) :
    LeafEquation F hg σ q f B ↔ ChartEquation z F hg σ q f B := by
  constructor
  · intro h ψ hψ hk
    exact (test_iff z F hg σ q f B hψ).mp (h _ (test_comp z hψ hk))
  · intro h φ hφ
    obtain ⟨ψ,hψ,hk,rfl⟩ := test_symm z hφ
    exact (test_iff z F hg σ q f B hψ).mpr (h ψ hψ hk)

end Curvature.LeafInverse
