import Curvature.ClassicalLapse.NormalFields
import Curvature.ClassicalLapse.InitialCharts.Basic
import Curvature.ClassicalLapse.MetricComparison

/-!
# Comparison on the original labels up to a common finite time

An open-ended prefix suffices even for a closed development. No
bound on the terminal slice is used. The essential supremum in
the assumption is taken with the full completed slice volume.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf)
open ClassicalLapse (tensorSize tensor_size_top flow_comparison EndData)
local notation "S" => 𝓘(ℝ,X)
universe u
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) {b b' κ r : ℝ}

theorem label_point (hκ : 0 ≤ κ) (hk : ∀ s : J, s.val < b →
    tensorSize (d.product.riemannian d.space s) ⊤
      (Tensor.ofFormField (d.product.second d.space s.val)) ≤ ENNReal.ofReal κ)
    (s : J) (hs : s.val < b) (p : D.M) :
    (d.product.riemannian d.space s).tensorNorm
      (Tensor.ofFormField (d.product.second d.space s.val) p) ≤ κ := by
  have hh := hk s hs
  rw [tensor_size_top (d.product.riemannian d.space s)
    (T := Tensor.ofFormField (d.product.second d.space s.val)) (d.labelledDatum s).k_regular] at hh
  exact (ENNReal.ofReal_le_ofReal_iff hκ).mp (iSup_le_iff.mp hh p)

variable (hd : d.Smooth) (P : EndData D) (hb : 0 < b) (hJ : Ico 0 b ⊆ J.carrier)
    (hκ : 0 ≤ κ) (hk : ∀ s : J, s.val < b →
      tensorSize (d.product.riemannian d.space s) ⊤
        (Tensor.ofFormField (d.product.second d.space s.val)) ≤ ENNReal.ofReal κ)
    (hr : 0 ≤ r) (hrb : r < b)

include hd P hb hJ hκ hk hr hrb

theorem label_metric_comparison (p : D.M) (v : TangentSpace S p) :
    Real.exp (-(2*b*κ)) * D.g p v v ≤ d.product.metric r p v v ∧
      d.product.metric r p v v ≤ Real.exp (2*b*κ) * D.g p v v := by
  letI := P.noncompact
  have hn (s) (hs : s ∈ Ico 0 b) (x : D.M) : |d.labelLapse s x| ≤ 1 := by
    have hu := d.labelRange hd ⟨s,hJ hs⟩ x
    exact (abs_of_pos hu.1).trans_le hu.2
  have he := flow_comparison (J := Ico 0 b) (G := d.product.metric)
    (k := d.product.second d.space) (n := d.labelLapse) ordConnected_Ico
    (left_mem_Ico.mpr hb) (fun s hs => d.product.riemannian d.space ⟨s,hJ hs⟩)
    zero_le_one hκ hn (fun s hs => d.label_point hκ hk ⟨s,hJ hs⟩ hs.2)
    (fun x u s hs => ((d.labelEvol hd ⟨s,hJ hs⟩ x u u).mono hJ).continuousWithinAt)
    (fun s hs x u => (d.labelEvol hd ⟨s,hJ (interior_subset hs)⟩ x u u).hasDerivAt
      (mem_of_superset (mem_interior_iff_mem_nhds.mp hs) hJ)) (show r ∈ Ico 0 b from ⟨hr,hrb⟩) p v
  have hm : 2*1*κ*|r-0| ≤ 2*b*κ := by
    rw [sub_zero,abs_of_nonneg hr]
    nlinarith
  have hv : 0 ≤ D.g p v v := by
    by_cases hz : v = 0
    · simp [hz]
    exact (D.metric.positive p _ hz).le
  rw [d.initial_metric] at he
  exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hm)) hv).trans he.1,
    he.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hm) hv)⟩

theorem end_comparison :
    Green.Comparison (d.product.metric r) P.Φ P.Φ.source (P.Λ * Real.exp (2*b*κ)) := by
  have hC : 1 ≤ Real.exp (2*b*κ) := Real.one_le_exp_iff.mpr (by positivity)
  refine ⟨Subset.rfl,one_le_mul_of_one_le_of_one_le P.one hC,?_⟩
  rintro _ ⟨p,hp,rfl⟩ v
  obtain ⟨hl,hu⟩ := P.comparison.bound _ (mem_image_of_mem _ hp) v
  rw [Curvature.Atlas.coefficients_apply P.atlas hp] at hl hu ⊢
  obtain ⟨hl',hu'⟩ := d.label_metric_comparison hd P hb hJ hκ hk hr hrb p
    ((Curvature.Atlas.differential P.atlas hp).symm v)
  rw [Real.exp_neg] at hl'
  have hc := (Real.exp_pos (2*b*κ)).le
  rw [_root_.mul_inv_rev,mul_assoc (Real.exp (2*b*κ))⁻¹,mul_comm P.Λ,
    mul_assoc (Real.exp (2*b*κ))]
  exact ⟨(mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hc)).trans hl',
    hu'.trans (mul_le_mul_of_nonneg_left hu hc)⟩

theorem end_comparison_of_le (hbb : b ≤ b') :
    Green.Comparison (d.product.metric r) P.Φ P.Φ.source (P.Λ * Real.exp (2*b'*κ)) := by
  have h := d.end_comparison hd P hb hJ hκ hk hr hrb
  have hm : P.Λ * Real.exp (2*b*κ) ≤ P.Λ * Real.exp (2*b'*κ) := by
    have := P.one
    gcongr
  refine ⟨h.source,h.one.trans hm,fun y hy v => ?_⟩
  obtain ⟨hl,hu⟩ := h.bound y hy v
  exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ h.positive hm)
    (sq_nonneg ‖v‖) |>.trans hl),
      hu.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))⟩

end Curvature.Development
