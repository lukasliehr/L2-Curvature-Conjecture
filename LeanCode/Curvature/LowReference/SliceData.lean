import Curvature.Coulomb.Window.Norms
import Curvature.LeafHessian.Data
import Curvature.LowReference.Global
import Curvature.ProductSlab.Representatives
import Curvature.Strategy.Framed.Estimates.Charts

/-!
# Common chart parameters for the intrinsic estimates

Definition `st:fm179-2:slice-data`. The product is a `JetData` in the original normal labels, with
the mixed connection matrices `A_a`. Changing the sign of the first row gives the lowered matrices
of the paired geometric formulas. The path of `1 - n` takes values in the energy space with the sum
norm `‖u‖₆ + ‖Du‖₂`. The gradient norm gives the same paths and the same norm derivatives, and so do
the sum and the square sum over the weak multi-indices in `H^m`.

On every leaf the identity chart and the given spatial frame carry the data of the scalar Hessian
with common numbers `R_*, K_ℓ`, one admissible family of Euclidean constants and two tolerances. The
eigenvalues of `g⁻¹` lie in `[1-γ,1+γ]`, so `‖g - I‖ ≤ γ/(1-γ) ≤ δ_*` in the operator norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference

open Bel (ChartPoint)
open Connection (lower)
open Connection.Buffer (H)
open Harmonic (X)
open LeafHessian (HessianData Tolerances)
open Optical.Lapse (cartesian slab)
open ReferenceLapse (Admissible chartTolerance chartTolerance_pos)
open Sobolev (ScalarEnergy classicalGradient S₃)

/-! ### The two norms of the Sobolev spaces -/

section Norms

/-- The identity between the gradient norm and the sum norm of the scalar energy space. -/
def energyEquiv : Elliptic.DotH1 ℝ ℝ ≃L[ℝ] ScalarEnergy :=
  ProductSlab.energy.toContinuousLinearEquivOfBounds (S₃+1) 1
    (fun u => by
      rw [ScalarEnergy.norm_eq, ProductSlab.energy_value, ProductSlab.energy_gradient,
        Sobolev.Homogeneous.DotH1.norm_gradient, add_mul, one_mul]
      exact add_le_add_left u.value_bound _)
    fun w => by
      obtain ⟨u, rfl⟩ := ProductSlab.energy.surjective w
      rw [LinearEquiv.symm_apply_apply, one_mul, ScalarEnergy.norm_eq, ProductSlab.energy_gradient,
        Sobolev.Homogeneous.DotH1.norm_gradient]
      exact le_add_of_nonneg_left (norm_nonneg _)

theorem energyEquiv_value (u : Elliptic.DotH1 ℝ ℝ) :
    ScalarEnergy.value (energyEquiv u) = u.value := ProductSlab.energy_value u

theorem energyEquiv_gradient (u : Elliptic.DotH1 ℝ ℝ) :
    ScalarEnergy.gradient (energyEquiv u) = u.gradient := rfl

/-- The sum norm is `‖u‖₆ + ‖Du‖₂`. The other norm is `‖Du‖₂`. -/
theorem energyEquiv_norm (u : Elliptic.DotH1 ℝ ℝ) :
    ‖energyEquiv u‖ = ‖u.value‖ + ‖u‖ := by
  rw [ScalarEnergy.norm_eq, energyEquiv_value, energyEquiv_gradient,
    Sobolev.Homogeneous.DotH1.norm_gradient]

/-- A linear homeomorphism maps the norm derivatives of every path to those of its image. -/
theorem iterated_equiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃L[ℝ] F) (y : ℝ → E) {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) (j : ℕ) {t : ℝ} (ht : t ∈ I) :
    iteratedDerivWithin j (fun t => L (y t)) I t = L (iteratedDerivWithin j y I t) := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin]
  exact congrArg (fun T => T fun _ => (1:ℝ)) (L.iteratedFDerivWithin_comp_left y hI ht j)

variable {a b : ℝ} {k : ℕ∞}

/-- The sum norm and the gradient norm have the same paths and the same norm derivatives. -/
theorem energy_paths (hab : a < b) (u : ℝ → Elliptic.DotH1 ℝ ℝ) :
    (ContDiffOn ℝ k (fun t => energyEquiv (u t)) (Icc a b) ↔ ContDiffOn ℝ k u (Icc a b)) ∧
    ∀ j : ℕ, ∀ t ∈ Icc a b, iteratedDerivWithin j (fun t => energyEquiv (u t)) (Icc a b) t =
      energyEquiv (iteratedDerivWithin j u (Icc a b) t) :=
  ⟨Coulomb.Window.curve_equiv _ (uniqueDiffOn_Icc hab), fun j _ ht =>
    iterated_equiv _ u (uniqueDiffOn_Icc hab) j ht⟩

/-- The sum and the square sum over the weak multi-indices in `H^m` have the same paths and the
same norm derivatives. -/
theorem sobolev_paths {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {m : ℕ} (hab : a < b) (u : ℝ → H m V) :
    (ContDiffOn ℝ k (fun t => Coulomb.Window.square m V (u t)) (Icc a b) ↔
      ContDiffOn ℝ k u (Icc a b)) ∧
    ∀ j : ℕ, ∀ t ∈ Icc a b,
      iteratedDerivWithin j (fun t => Coulomb.Window.square m V (u t)) (Icc a b) t =
        Coulomb.Window.square m V (iteratedDerivWithin j u (Icc a b) t) :=
  ⟨Coulomb.Window.curve_equiv _ (uniqueDiffOn_Icc hab), fun j _ ht =>
    iterated_equiv _ u (uniqueDiffOn_Icc hab) j ht⟩

end Norms

/-! ### The tolerances -/

section Tolerance

/-- The tolerances of `st:fm179-2:slice-data`(2) for one admissible family `M` of Euclidean
constants: `0 < γ, β < 1/10`, `γ ≤ min{γ₀, (2 max{M₂,M_{3/2}})⁻¹}`, `β ≤ (2 max_Q M_p)⁻¹` and the
test `γ/(1-γ) ≤ δ_*` against the tolerance of the differentiated lapse bounds. -/
structure SliceTolerances (M : ℝ → ℝ) (γ β : ℝ) : Prop extends Tolerances M γ β where
  lapse : γ / (1-γ) ≤ chartTolerance

/-- The last test bounds `γ` itself. -/
theorem lapse_test {γ δ : ℝ} (hγ : γ < 1) (hδ : 0 ≤ δ) : γ / (1-γ) ≤ δ ↔ γ ≤ δ / (1+δ) := by
  rw [div_le_iff₀ (by linarith), le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- For every admissible family the tolerances exist below any prescribed positive number. -/
theorem sliceTolerances_exist {M : ℝ → ℝ} (hM : Admissible M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ β, SliceTolerances M γ β ∧ γ ≤ δ ∧ β ≤ δ := by
  have hc := chartTolerance_pos
  have hp : 0 < chartTolerance / (1+chartTolerance) := div_pos hc (by linarith)
  obtain ⟨γ, β, h, h₁, h₂⟩ := LeafHessian.tolerances_exist hM (lt_min hδ hp)
  exact ⟨γ, β, ⟨h, (lapse_test (h.first.2.trans (by norm_num)) hc.le).mpr
    (h₁.trans (min_le_right _ _))⟩, h₁.trans (min_le_left _ _), h₂.trans (min_le_left _ _)⟩

/-- When the eigenvalues of `A⁻¹` lie within `γ` of one, those of `A` lie within `γ/(1-γ)`. -/
theorem error_inversion {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A.det) {γ : ℝ} (hγ : γ < 1)
    (h : ‖euclideanOperator (A⁻¹ - 1)‖ ≤ γ) : ‖euclideanOperator (A - 1)‖ ≤ γ / (1-γ) := by
  have h₀ : 0 ≤ γ := (norm_nonneg _).trans h
  have h₁ : euclideanOperator A = euclideanOperator (A - 1) + ContinuousLinearMap.id ℝ _ := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [add_apply, ContinuousLinearMap.id_apply, euclideanOperator_apply, euclideanOperator_apply,
      Matrix.sub_mulVec, Matrix.one_mulVec, WithLp.toLp_sub, WithLp.toLp_ofLp, sub_add_cancel]
  have h₂ : ‖euclideanOperator A‖ ≤ ‖euclideanOperator (A - 1)‖ + 1 := by
    rw [h₁]
    exact (norm_add_le _ _).trans (add_le_add_right ContinuousLinearMap.norm_id_le _)
  have h₃ := (Optical.Lapse.error_of_inverse hA le_rfl h).trans (mul_le_mul_of_nonneg_right h₂ h₀)
  rw [le_div_iff₀ (by linarith)]
  linarith

end Tolerance

namespace JetData

variable {S Λ : ℝ} (D : JetData S Λ)

/-! ### The mixed and the lowered matrices and the path of the lapse -/

/-- The lowered matrices arise from the mixed ones by a change of sign in the first row. Their
entries are `g(D_{e_a} e_β, e_α)`, and they are skew. -/
theorem lowered_matrices (a : Fin 4) {z : ChartPoint} (hz : z ∈ slab S) :
    (∀ β, lower (D.A a z) 0 β = -D.A a z 0 β) ∧
    (∀ (i : Fin 3) β, lower (D.A a z) i.succ β = D.A a z i.succ β) ∧
    ∀ α β, lower (D.A a z) α β =
        D.metric z (D.derivative (D.e β) z (D.e a z)) (D.e α z) ∧
      lower (D.A a z) α β = -lower (D.A a z) β α := by
  refine ⟨fun β => ?_, fun i β => ?_, fun α β => ⟨D.conn_eq hz a α β, D.conn_skew hz a α β⟩⟩
  · rw [lower, Matrix.of_apply]
    simp [Connection.sign]
  · exact Connection.Setting.lower_succ _ _ _

/-- The defect `1 - n` is a smooth path in the energy space with the sum norm. Each norm derivative
represents the classical time derivative and its gradient. -/
theorem energy_path : ∃ w : ℝ → ScalarEnergy, ContDiffOn ℝ ∞ w (Icc 0 S) ∧
    ∀ k : ℕ, ∀ t ∈ Icc 0 S,
      ScalarEnergy.value (iteratedDerivWithin k w (Icc 0 S) t) =ᵐ[volume]
          (fun x : X => ((timeDerivative 0 S)^[k] fun z => 1 - D.n z) (t,x)) ∧
        ScalarEnergy.gradient (iteratedDerivWithin k w (Icc 0 S) t) =ᵐ[volume]
          classicalGradient fun x : X => ((timeDerivative 0 S)^[k] fun z => 1 - D.n z) (t,x) := by
  have hN := D.deviation_class
  obtain ⟨u, hu, he⟩ := (normalized_jets D.length hN.bounded.smooth hN.six hN.gradient.path).2.1
  rw [Connection.Buffer.Path, if_neg D.length.ne] at hu
  obtain ⟨hp, hd⟩ := energy_paths (k := ⊤) D.length u
  refine ⟨fun t => energyEquiv (u t), hp.mpr hu, fun k t ht => ?_⟩
  rw [hd k t ht, energyEquiv_value, energyEquiv_gradient]
  exact he k t ht

/-- The path of `1 - n` is continuously differentiable for the sum norm. -/
theorem lapse_path : D.EnergyPath := by
  obtain ⟨w, hw, he⟩ := D.energy_path
  refine ⟨w, hw.of_le (by simp), fun t ht => ?_⟩
  have h := (he 0 t ht).1
  rwa [iteratedDerivWithin_zero] at h

/-! ### The chart data -/

/-- **Definition** `st:fm179-2:slice-data`. In the original labels and the given spatial frame every
leaf carries the data of the scalar Hessian, with common numbers `R, K ≥ 1`, one admissible family
`M` of Euclidean constants and common tolerances `γ, β`. -/
structure SliceData (R K : ℝ) (M : ℝ → ℝ) (γ β : ℝ) : Prop extends SliceTolerances M γ β where
  charts : ∀ {t : ℝ} (ht : t ∈ Icc 0 S),
    HessianData cartesian (D.leafBasis ht) (D.leaf_riemannian ht) R K γ β

namespace SliceData

variable {D} {R K : ℝ} {M : ℝ → ℝ} {γ β : ℝ} (h : D.SliceData R K M γ β)
include h

theorem one_le : 1 ≤ R ∧ 1 ≤ K :=
  ⟨(h.charts (left_mem_Icc.mpr D.length.le)).radius,
    (h.charts (left_mem_Icc.mpr D.length.le)).bound⟩

/-- The metric is within `γ/(1-γ)` of the Euclidean metric in the essential operator norm. -/
theorem metric_essential {t : ℝ} (ht : t ∈ Icc 0 S) :
    eLpNorm (fun x => euclideanOperator (MetricWeights.matrix (D.leafMetric t) x - 1)) ⊤ volume ≤
      ENNReal.ofReal (γ / (1-γ)) := by
  have hp (x : X) := LeafInverse.matrix_pos cartesian (D.leaf_riemannian ht) x
  have hi := (h.charts ht).inverse_le
  unfold LeafHessian.inverseError at hi
  rw [Optical.Lapse.cartesian_metric] at hp hi
  rw [eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [ae_le_eLpNormEssSup (μ := (volume : Measure X))
    (f := fun y => euclideanOperator ((MetricWeights.matrix (D.leafMetric t) y)⁻¹ - 1))] with x hx
  rw [← eLpNorm_exponent_top, ← ofReal_norm] at hx
  exact error_inversion (isUnit_iff_ne_zero.mpr (hp x).det_pos.ne') (by linarith [h.first.2])
    ((ENNReal.ofReal_le_ofReal_iff h.first.1.le).mp (hx.trans hi))

/-- The leaves satisfy the closeness test of the differentiated lapse bounds. -/
theorem near {t : ℝ} (ht : t ∈ Icc 0 S) : D.Near t :=
  (h.metric_essential ht).trans (ENNReal.ofReal_le_ofReal h.lapse)

/-- The bound of the metric holds at every point. -/
theorem metric_error {t : ℝ} (ht : t ∈ Icc 0 S) (x : X) :
    ‖euclideanOperator (MetricWeights.matrix (D.leafMetric t) x - 1)‖ ≤ γ / (1-γ) := by
  have hc := LeafHessian.metricError_continuous cartesian (D.leaf_riemannian ht)
  unfold LeafHessian.metricError at hc
  rw [Optical.Lapse.cartesian_metric] at hc
  exact LeafHessian.bound_everywhere hc
    (div_nonneg h.first.1.le (by linarith [h.first.2])) (h.metric_essential ht) x

end SliceData

end JetData

end Curvature.LowReference
