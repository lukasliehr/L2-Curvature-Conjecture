import Curvature.ClassicalLapse.MetricComparison.General
import Curvature.ClassicalLapse.Notation.Sizes
import Curvature.Weighted.Elliptic.Comparison.Charts

/-!
# All-time comparisons in the fixed atlas

The distance between any two times is at most the interval length.
This gives the explicit multiplier used on the whole target of
every chart, for covariant and contravariant indices alike.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Matrix
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.ClassicalLapse.Family
open Harmonic (X volumeMeasure metricMatrix)
open Green (Comparison)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] {N : ℕ} {A : Atlas M N}
    {a b base : ℝ} (F : Family A a b base)

theorem one_le_C : 1 ≤ F.C :=
  Real.one_le_exp_iff.mpr (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr F.lt.le)) F.K_nonneg)

theorem metric_comparison (t : ℝ) (ht : t ∈ Icc a b) (p : M) (v : TangentSpace I p) :
    F.C⁻¹ * F.g base p v v ≤ F.g t p v v ∧ F.g t p v v ≤ F.C * F.g base p v v := by
  have hn (s) (hs : s ∈ Icc a b) (x : M) : |F.n s x| ≤ 1 :=
    (abs_of_pos (F.n_range s hs x).1).trans_le (F.n_range s hs x).2
  have he := flow_comparison (J := Icc a b) (G := F.g) (k := F.k) (n := F.n)
    ordConnected_Icc F.base_mem F.metric zero_le_one F.K_nonneg hn F.k_bound
    (fun x u s hs => (F.evolution s hs x u u).continuousWithinAt)
    (fun s hs x u => (F.evolution s (interior_subset hs) x u u).hasDerivAt
      (mem_interior_iff_mem_nhds.mp hs)) ht p v
  have hd : |t-base| ≤ b-a := abs_le.mpr ⟨by linarith [ht.1,F.base_mem.2],
    by linarith [ht.2,F.base_mem.1]⟩
  have hm : 2*1*F.K*|t-base| ≤ 2*(b-a)*F.K := by
    nlinarith [mul_le_mul_of_nonneg_left hd F.K_nonneg]
  have hv : 0 ≤ F.g base p v v := by
    by_cases hz : v = 0
    · simp [hz]
    exact ((F.metric base F.base_mem).positive _ _ hz).le
  rw [C,← Real.exp_neg]
  exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hm)) hv).trans he.1,
    he.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hm) hv)⟩

theorem chart_comparison (t : ℝ) (ht : t ∈ Icc a b) (i : Fin (N+1)) :
    Comparison (F.g t) (A.chart i) (A.chart i).source (F.c * F.C) := by
  refine ⟨Subset.rfl,one_le_mul_of_one_le_of_one_le F.one F.one_le_C,?_⟩
  rintro _ ⟨p,hp,rfl⟩ v
  obtain ⟨hl,hu⟩ := (F.comparison i).bound _ (mem_image_of_mem _ hp) v
  rw [Curvature.Atlas.coefficients_apply (A.atlas i) hp] at hl hu ⊢
  obtain ⟨hl',hu'⟩ := F.metric_comparison t ht p ((Curvature.Atlas.differential (A.atlas i) hp).symm v)
  have hc := zero_lt_one.trans_le F.one_le_C
  rw [ _root_.mul_inv_rev,mul_assoc,mul_comm F.c,mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hc.le)).trans hl',
    hu'.trans (mul_le_mul_of_nonneg_left hu hc.le)⟩

def ends (t : ℝ) (ht : t ∈ Icc a b) : Hilbert.ControlledEnds (F.metric t ht) 1 1 (F.c * F.C) :=
  A.ends (F.metric t ht) (F.chart_comparison t ht 0)

theorem matrices (t : ℝ) (ht : t ∈ Icc a b) (i : Fin (N+1)) (y : X)
    (hy : y ∈ (A.chart i).target) :
    let G := metricMatrix (A.chart i) (F.g t) y
    let L := F.c * F.C
    ∀ v : X, (L⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ G *ᵥ v.ofLp ∧ v.ofLp ⬝ᵥ G *ᵥ v.ofLp ≤ L * ‖v‖^2) ∧
      (L⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ G⁻¹ *ᵥ v.ofLp ∧ v.ofLp ⬝ᵥ G⁻¹ *ᵥ v.ofLp ≤ L * ‖v‖^2) := by
  intro G L
  have h := F.chart_comparison t ht i
  have he (v : X) : L⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ G *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ G *ᵥ v.ofLp ≤ L * ‖v‖^2 := by
    unfold G
    rw [Harmonic.metric_quadratic]
    exact h.bound y ((A.chart i).image_source_eq_target.ge hy) v
  have hi := (positive_matrix_bounds ((Harmonic.coordinate_metric
    (F.metric t ht) (A.atlas i)).symm hy) (inv_pos.mpr h.positive)
    ((inv_le_one_of_one_le₀ h.one).trans h.one) he).2.2
  rw [inv_inv] at hi
  exact fun v => ⟨he v,hi v⟩

theorem tensor (t : ℝ) (ht : t ∈ Icc a b) (i : Fin (N+1)) (y : X)
    (hy : y ∈ (A.chart i).target) {r s : ℕ} (T : Tensor.Field X M r s) :
    let L := F.c * F.C
    let u := (F.metric t ht).tensorNorm (T ((A.chart i).symm y))
    L ^ (-((↑(r+s) : ℝ)/2)) * u ≤ ‖A.components T i y‖ ∧
      ‖A.components T i y‖ ≤ L ^ ((↑(r+s) : ℝ)/2) * u := by
  intro L u
  have hc := F.chart_comparison t ht i
  obtain ⟨hl,hu⟩ := Weighted.Elliptic.tensor_comparison (F.metric t ht) (A.atlas i)
    hc ((A.chart i).image_source_eq_target.ge hy) T
  have hp := Real.rpow_pos_of_pos hc.positive ((↑(r+s) : ℝ)/2)
  rw [Real.rpow_neg hc.positive.le] at hl ⊢
  exact ⟨(inv_mul_le_iff₀ hp).mpr hu,(inv_mul_le_iff₀ hp).mp hl⟩

theorem density (i : Fin (N+1)) (y : X) (hy : y ∈ (A.chart i).target) :
    F.c ^ (-(3/2:ℝ)) ≤
      (MetricCoordinates.fromAtlas (A.atlas i)).density (EuclideanSpace.basisFun (Fin 3) ℝ)
        (F.g base) y ∧
    (MetricCoordinates.fromAtlas (A.atlas i)).density (EuclideanSpace.basisFun (Fin 3) ℝ)
      (F.g base) y ≤ F.c ^ (3/2:ℝ) := by
  rw [Harmonic.density_eq_sqrt_det (F.metric base F.base_mem) (A.atlas i) hy]
  exact (F.comparison i).density (F.metric base F.base_mem) (A.atlas i)
    ((A.chart i).image_source_eq_target.ge hy)

end Curvature.ClassicalLapse.Family
