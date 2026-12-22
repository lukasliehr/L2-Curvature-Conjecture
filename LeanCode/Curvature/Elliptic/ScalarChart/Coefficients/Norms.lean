import Curvature.Elliptic.ScalarChart.Coefficients.Tensor
import Curvature.Measure.CoordinateDensity.Scalar

/-!
# Chart and leaf norms of arrays

Part 7, `st:fd038-2:coefficients`. The density lies between `2^{-3/2}` and `2^{3/2}`, so
Lebesgue measure and the leaf volume have the same null sets and all extended `Lᵖ` norms
are comparable, including the essential supremum. A pointwise factor `2^a` between two
arrays gives the factor `2^{a + 3/(2p)}` between their norms. It is `a = 0` for scalar
entries, `a = 1/2` for `DF` and `dF`, and `a = (r+t)/2` for tensors of rank `(r,t)`.
-/

open Filter MeasureTheory Set Matrix Manifold
open scoped ENNReal ContDiff Matrix.Norms.Frobenius RealInnerProductSpace Manifold
noncomputable section

namespace Curvature.Elliptic.ScalarChart

open CoordinateDensity (eLpNorm_le_of_measure_le)
open Initial.ForcedStrip (AmbientTensor)
open Initial.ForcedStrip.Norms (length length_nonneg change)
open ReferenceChart (Orthonormal read d d_weak leafMeasure leafNorm tensorNorm)

variable {g e : Field Mat} {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    {p : ℝ≥0∞} {a : ℝ}

/-- For `p ≥ 1` the factors have an upper bound independent of `p`. -/
theorem factor_le (a : ℝ) (hp : 1 ≤ p) :
    (2:ℝ) ^ (a + 3/(2*p.toReal)) ≤ (2:ℝ) ^ (a + 3/2) := by
  refine Real.rpow_le_rpow_of_exponent_le one_le_two (add_le_add_right ?_ a)
  by_cases ht : p = ⊤
  · simp only [ht, ENNReal.toReal_top, mul_zero, div_zero]
    norm_num
  · have h₁ : 1 ≤ p.toReal := (ENNReal.toReal_mono ht hp)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)

namespace Metric
variable (hg : Metric g)
include hg

/-- The leaf measure is the Riemannian volume of the metric with the matrix `g`. -/
theorem volume_eq : Harmonic.volumeMeasure hg.riemannian = leafMeasure g := by
  refine (MetricWeights.volume_eq hg.riemannian).trans ?_
  rw [MetricWeights.measure, leafMeasure, Initial.Continuity.dV]
  simp only [MetricWeights.weight, weights_matrix]

theorem leaf_le : leafMeasure g ≤ ENNReal.ofReal densityBound • volume := by
  rw [← withDensity_const]
  exact withDensity_mono (.of_forall fun x => ENNReal.ofReal_le_ofReal (hg.bounds_q x).2.1)

theorem volume_le : volume ≤ ENNReal.ofReal densityBound • leafMeasure g := by
  have hp := densityBound_pos
  rw [leafMeasure, Initial.Continuity.dV, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  conv_lhs => rw [← withDensity_one (μ := (volume : Measure Point))]
  refine withDensity_mono (.of_forall fun x => ?_)
  rw [Pi.one_apply, Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul hp.le, ENNReal.one_le_ofReal]
  exact (inv_le_iff_one_le_mul₀' hp).mp (hg.bounds_q x).1

/-- The same null sets. -/
theorem ae_iff {P : Point → Prop} : (∀ᵐ x ∂leafMeasure g, P x) ↔ ∀ᵐ x, P x :=
  ⟨fun h => (Measure.absolutelyContinuous_of_le_smul hg.volume_le).ae_le h,
    fun h => (Measure.absolutelyContinuous_of_le_smul hg.leaf_le).ae_le h⟩

omit hg in
private theorem half {N : Field V} {M : Field W} {μ ν : Measure Point}
    (hm : μ ≤ ENNReal.ofReal densityBound • ν)
    (h : ∀ᵐ x ∂ν, ‖N x‖ ≤ (2:ℝ) ^ a * ‖M x‖) (p : ℝ≥0∞) :
    eLpNorm N p μ ≤ ENNReal.ofReal ((2:ℝ) ^ (a + 3/(2*p.toReal))) * eLpNorm M p ν := by
  have he : densityBound ^ (p.toReal)⁻¹ * (2:ℝ) ^ a = (2:ℝ) ^ (a + 3/(2*p.toReal)) := by
    rw [densityBound, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  refine (eLpNorm_le_of_measure_le densityBound_pos hm N p).trans ?_
  refine (mul_le_mul_right (eLpNorm_le_mul_eLpNorm_of_ae_le_mul h p) _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg densityBound_pos.le _), he]

/-- The norm comparison from a pointwise comparison. No measurability is needed and the
norms may be infinite. -/
theorem norm_comparison {N : Field V} {M : Field W}
    (h : ∀ᵐ x, (2:ℝ) ^ (-a) * ‖M x‖ ≤ ‖N x‖ ∧ ‖N x‖ ≤ (2:ℝ) ^ a * ‖M x‖) (p : ℝ≥0∞) :
    leafNorm g p N ≤ ENNReal.ofReal ((2:ℝ) ^ (a + 3/(2*p.toReal))) * eLpNorm M p volume ∧
    eLpNorm M p volume ≤ ENNReal.ofReal ((2:ℝ) ^ (a + 3/(2*p.toReal))) * leafNorm g p N := by
  refine ⟨half hg.leaf_le (h.mono fun x hx => hx.2) p,
    half hg.volume_le (hg.ae_iff.mpr (h.mono fun x hx => ?_)) p⟩
  have hx := hx.1
  rwa [Real.rpow_neg (by norm_num), inv_mul_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)] at hx

/-- Arrays of scalar entries, for every exponent including the essential supremum. -/
theorem array_norms (F : Field V) (p : ℝ≥0∞) :
    (leafNorm g p F ≤ ENNReal.ofReal ((2:ℝ) ^ (3/(2*p.toReal))) * eLpNorm F p volume ∧
      eLpNorm F p volume ≤ ENNReal.ofReal ((2:ℝ) ^ (3/(2*p.toReal))) * leafNorm g p F) ∧
    (MemLp F p (leafMeasure g) ↔ MemLp F p volume) := by
  have h := hg.norm_comparison (N := F) (M := F) (a := 0) (.of_forall fun x => by simp) p
  rw [zero_add] at h
  exact ⟨h, fun hF => hF.of_measure_le_smul ENNReal.ofReal_ne_top hg.volume_le,
    fun hF => hF.of_measure_le_smul ENNReal.ofReal_ne_top hg.leaf_le⟩

/-- Tensor arrays of rank `(r,t)`, with a factor `2^{1/2}` for each slot. -/
theorem tensor_norms {r t : ℕ} (U : Field (AmbientTensor r t)) (p : ℝ≥0∞) :
    tensorNorm g p U ≤ ENNReal.ofReal ((2:ℝ) ^ ((↑(r+t) : ℝ)/2 + 3/(2*p.toReal))) *
      eLpNorm U p volume ∧
    eLpNorm U p volume ≤ ENNReal.ofReal ((2:ℝ) ^ ((↑(r+t) : ℝ)/2 + 3/(2*p.toReal))) *
      tensorNorm g p U := by
  refine hg.norm_comparison (.of_forall fun x => ?_) p
  rw [Real.norm_of_nonneg (length_nonneg _ _)]
  exact hg.length_bounds x (U x)

/-- Finite families of such tensors, for instance with values in a Euclidean space. -/
theorem family_norms {ι : Type*} [Fintype ι] {r t : ℕ} (U : Field (ι → AmbientTensor r t))
    (p : ℝ≥0∞) :
    let N : Field (EuclideanSpace ℝ ι) := fun x => WithLp.toLp 2 fun i => length (g x) (U x i)
    let M : Field (PiLp 2 fun _ : ι => AmbientTensor r t) := fun x => WithLp.toLp 2 (U x)
    leafNorm g p N ≤ ENNReal.ofReal ((2:ℝ) ^ ((↑(r+t) : ℝ)/2 + 3/(2*p.toReal))) *
      eLpNorm M p volume ∧
    eLpNorm M p volume ≤ ENNReal.ofReal ((2:ℝ) ^ ((↑(r+t) : ℝ)/2 + 3/(2*p.toReal))) *
      leafNorm g p N := by
  intro N M
  refine hg.norm_comparison (.of_forall fun x => ?_) p
  have hc := Real.rpow_nonneg (zero_le_two (α := ℝ)) ((↑(r+t) : ℝ)/2)
  have hd := Real.rpow_nonneg (zero_le_two (α := ℝ)) (-((↑(r+t) : ℝ)/2))
  have hN : ‖N x‖ ^ 2 = ∑ i, length (g x) (U x i) ^ 2 := EuclideanSpace.real_norm_sq_eq _
  have hM : ‖M x‖ ^ 2 = ∑ i, ‖U x i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow, hN, hM, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hd (norm_nonneg _)) (hg.length_bounds x (U x i)).1 _
  · apply le_of_sq_le_sq _ (mul_nonneg hc (norm_nonneg _))
    rw [mul_pow, hN, hM, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (length_nonneg _ _) (hg.length_bounds x (U x i)).2 _

/-- The components in an orthonormal frame have the same leaf norm. -/
theorem frame_norm (he : Orthonormal g e) {r t : ℕ} (U : Field (AmbientTensor r t))
    (p : ℝ≥0∞) : leafNorm g p (fun x => change (e x)⁻¹ (e x)ᵀ (U x)) = tensorNorm g p U :=
  eLpNorm_congr_norm_ae (.of_forall fun x => by
    rw [hg.frame_components x (orthonormal_iff.mp he x), Real.norm_of_nonneg (length_nonneg _ _)])

/-- Weak coordinate derivatives and frame derivatives. The array `DF` is any weak gradient
of `F`, in particular the ordered array `D 1 F` of the reference chart. -/
theorem gradient_norms {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (he : Orthonormal g e) {F : Field V} {G : Field (Form V)}
    (hF : WeakGradient ⊤ F G) (p : ℝ≥0∞) :
    d e F =ᵐ[volume] read e G ∧
    eLpNorm (ReferenceChart.D 1 F) p volume = eLpNorm G p volume ∧
    leafNorm g p (d e F) ≤
      ENNReal.ofReal ((2:ℝ) ^ ((1/2:ℝ) + 3/(2*p.toReal))) * eLpNorm G p volume ∧
    eLpNorm G p volume ≤
      ENNReal.ofReal ((2:ℝ) ^ ((1/2:ℝ) + 3/(2*p.toReal))) * leafNorm g p (d e F) := by
  have hd := d_weak e hF
  have hw : Weighted.gradient ⊤ F =ᵐ[volume] G := by
    have h (i : Index) : Sobolev.HasWeakPartial ⊤ (Mixed.unitIndex i) F (fun x => G x i) := by
      rw [Sobolev.HasWeakPartial, Weighted.coordinateDirections_unit]
      exact hF.2 i
    rw [← Weighted.vol_top]
    filter_upwards [ae_all_iff.mpr fun i => Weighted.derivative_unique (h i)] with x hx
    exact PiLp.ext hx
  refine ⟨hd, ?_, hg.norm_comparison (hd.mono fun x hx => ?_) p⟩
  · refine eLpNorm_congr_norm_ae (hw.mono fun x hx => ?_)
    rw [← hx]
    exact (Weighted.gradient_eq_ordered ⊤ F x).symm
  · have h := hg.read_bounds he G x
    rwa [hx, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]

end Metric

end Curvature.Elliptic.ScalarChart
