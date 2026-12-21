import Curvature.Geometry.Temporal.Conormal
import Curvature.Geometry.Temporal.Fields

/-!
# Smoothness of the normal on each full level

Definition 137.2. A smooth defining coordinate for the level gives a
smooth nonzero conormal. The sign of its pairing with the continuous
clock normal determines the correct smooth normalization locally.

See `st:classical-assembly:setting`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ, X)

open Chart
namespace Space
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Space I g J t)

private theorem local_sign {A : Type*} [TopologicalSpace A] {x : A} {b : A → ℝ}
    (hc : ContinuousAt b x) (hb : b x ≠ 0) :
    ∃ σ : ℝ, ∀ᶠ z in 𝓝 x, σ * |b z| = b z := by
  rcases hb.lt_or_gt with hx|hx
  · refine ⟨-1,?_⟩
    filter_upwards [hc.eventually (gt_mem_nhds hx)] with z hz
    rw [abs_of_neg (show b z < 0 from hz),neg_one_mul,neg_neg]
  · refine ⟨1,?_⟩
    filter_upwards [hc.eventually (lt_mem_nhds hx)] with z hz
    rw [abs_of_pos (show 0 < b z from hz),one_mul]

include h

/-- An open smooth representative of the normal restricted to one
leaf, without any ambient smoothness assumption on the clock normal. -/
theorem normal_extension {s : J} (p : Leaf J t s)
    {a : M} (ha : p.val ∈ (extChartAt I a).source) :
    ∃ (Z : E → E) (D : Set E), IsOpen D ∧ extChartAt I a p.val ∈ D ∧ ContDiffOn ℝ ∞ Z D ∧
      ∀ᶠ q in 𝓝 p, chartD I a q.val (normal I g t q.val) = Z (extChartAt I a q.val) := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨c,_⟩ := h.flatten s p
  obtain ⟨f,U,ho,hm,hf,he⟩ := c.forward p.val c.mem a ha
  obtain ⟨G,V,A⟩ := h.slab.metric.local_extension p.val a ha
  let m := fun q : Leaf J t s => extChartAt I a q.val
  let N := fun q : Leaf J t s => chartD I a q.val (normal I g t q.val)
  let α := fun y => (ContinuousLinearMap.fst ℝ ℝ X).comp (fderiv ℝ f y)
  let Y := fun y => (G y).inverse (α y)
  let R := fun y => -G y (Y y) (Y y)
  let b := fun q => -α (m q) (N q)
  have hc : ContMDiffAt I 𝓘(ℝ,E) ∞ (extChartAt I a) p.val :=
    contMDiffOn_extChartAt.contMDiffAt
      ((chartAt H a).open_source.mem_nhds (by rwa [← extChartAt_source I]))
  have hj : ContMDiffAt S 𝓘(ℝ,E) ∞ m p := hc.comp p (h.slab.smooth s p)
  have hN : ContinuousAt N p :=
    ((h.slab.normal_continuous a).continuousAt
      (extChartAt_source_mem_nhds' ha)).comp (h.slab.smooth s p).continuousAt
  have hα : ContDiffAt ℝ ∞ α (m p) :=
    contDiffAt_const.clm_comp ((hf.fderiv_of_isOpen ho (by simp)).contDiffAt (ho.mem_nhds hm))
  have hb : ContinuousAt b p := ((hα.continuousAt.comp hj.continuousAt).clm_apply hN).neg
  have hloc : ∀ᶠ q in 𝓝 p, b q ≠ 0 ∧ Y (m q) = b q • N q ∧ R (m q) = b q ^ 2 := by
    filter_upwards [(h.slab.smooth s p).continuousAt.preimage_mem_nhds
        (extChartAt_source_mem_nhds' ha),
      hj.continuousAt.preimage_mem_nhds (ho.mem_nhds hm),
      hj.continuousAt.preimage_mem_nhds (A.metric.isOpen.mem_nhds A.mem)] with q hq hu hv
    have H := h.level_conormal (q := q) c hq ho hu hf he
    have B : MetricRepresentative I g a q.val G V := ⟨hq,hv,A.metric,A.agrees⟩
    have h₁ : (α (m q)).comp (chartD I a q.val) = g q.val (b q • normal I g t q.val) := H.2
    have h₂ : Y (m q) = b q • N q := by
      change (G (extChartAt I a q.val)).inverse (α (m q)) = _
      rw [← h.slab.metric.toSmoothMetric.inverse_map B,h₁,
        (h.slab.metric.invertible q.val).inverse_apply_self,map_smul]
    refine ⟨H.1,h₂,?_⟩
    have h₃ : G (m q) (N q) (N q) = -1 :=
      (A.eval hq hv _ _).trans (h.slab.unit q.val)
    unfold R
    rw [h₂,map_smul (G (m q)),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,h₃]
    ring
  obtain ⟨σ,hσ⟩ := local_sign hb hloc.self_of_nhds.1
  have hr : 0 < R (m p) := by
    rw [hloc.self_of_nhds.2.2]
    exact sq_pos_of_ne_zero hloc.self_of_nhds.1
  have hinv : σ * Real.sqrt (R (m p)) ≠ 0 := by
    rw [hloc.self_of_nhds.2.2,Real.sqrt_sq_eq_abs,hσ.self_of_nhds]
    exact hloc.self_of_nhds.1
  let W := U ∩ V
  have hw : IsOpen W := ho.inter A.metric.isOpen
  have hY' : ContDiffOn ℝ ∞ Y W :=
    (A.metric.smooth_inverse.mono inter_subset_right).clm_apply
      (contDiffOn_const.clm_comp ((hf.fderiv_of_isOpen ho (by simp)).mono inter_subset_left))
  have hR' : ContDiffOn ℝ ∞ R W :=
    (((A.metric.smooth.mono inter_subset_right).clm_apply hY').clm_apply hY').neg
  let D := W ∩ R ⁻¹' Ioi 0
  have hd : IsOpen D := hR'.continuousOn.isOpen_inter_preimage hw isOpen_Ioi
  refine ⟨fun y => (σ * Real.sqrt (R y))⁻¹ • Y y, D,hd,⟨⟨hm,A.mem⟩,hr⟩,?_,?_⟩
  · have hs : σ ≠ 0 := left_ne_zero_of_mul hinv
    apply hd.contDiffOn_iff.mpr
    intro y hy
    have hp : 0 < R y := hy.2
    have hw' := hw.mem_nhds hy.1
    exact ((contDiffAt_const.mul ((hR'.contDiffAt hw').sqrt hp.ne')).inv
      (mul_ne_zero hs (Real.sqrt_pos.mpr hp).ne')).smul (hY'.contDiffAt hw')
  filter_upwards [hloc,hσ] with q hq hs
  change N q = (σ * Real.sqrt (R (m q)))⁻¹ • Y (m q)
  rw [hq.2.2,Real.sqrt_sq_eq_abs,hs,hq.2.1,inv_smul_smul₀ hq.1]

theorem normal_smooth (s : J) (a : M) :
    ContMDiffOn S 𝓘(ℝ,E) ∞ (fun p : Leaf J t s => chartD I a p.val (normal I g t p.val))
      ((inclusion J t s) ⁻¹' (extChartAt I a).source) := by
  intro p ha
  change p.val ∈ (extChartAt I a).source at ha
  obtain ⟨Z,D,ho,hm,hZ,he⟩ := h.normal_extension p ha
  have hc : ContMDiffAt I 𝓘(ℝ,E) ∞ (extChartAt I a) p.val :=
    contMDiffOn_extChartAt.contMDiffAt
      ((chartAt H a).open_source.mem_nhds (by rwa [← extChartAt_source I]))
  exact (((hZ.contDiffAt (ho.mem_nhds hm)).contMDiffAt.comp p
    (hc.comp p (h.slab.smooth s p))).congr_of_eventuallyEq he).contMDiffWithinAt

theorem spacelike (s : J) :
    Hypersurface.Spacelike (E := X) g (inclusion J t s)
      (fun p => normal I g t p.val) h.slab.orientation where
  spatial_dim := h.slab.spatial
  ambient_dim := h.slab.dimension
  atlas := h.atlas
  ambient := h.slab.metric
  embedding := h.slab.embedding s
  smooth := h.slab.smooth s
  positive := h.slab.slice_positive s
  normal_smooth := h.normal_smooth s
  unit p := h.slab.unit p.val
  normal p v := h.slab.metric.normal_orthogonal (h.slab.dt_slice s p v)
  future p := h.slab.normal_future p.val

end Space
end Curvature.Temporal
