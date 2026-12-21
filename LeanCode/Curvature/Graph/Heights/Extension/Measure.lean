import Curvature.Graph.Heights.Basic
import Curvature.Graph.SmoothMap.Labels.Representative
import Curvature.Weighted.Elliptic.Source.Uniform
import Curvature.Weighted.Elliptic.SourceSpace

/-!
# Extension from a single coordinate ball to the source space

In Step 1 of `st:fd030-3:heights`, compare the physical weight
on the compact chart image. The source norm at order zero then
requires only the bounded chart density and the finite ball volume.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Heights.Ball
open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData CoreAtlas)
open Weighted (LocalSobolev Region vol)
open Labels (Index label working read)
open SmoothMap (rep rep_ae rep_smooth read_contDiff)
open Harmonic (volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N}
    {S : Selection p E} {i : Index S} (P : Ball S i)
    {Λ δ : ℝ} (D : JacobiData Y) (hd : δ ∈ Ico (-1/2:ℝ) 0)
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (d : D.Member hg k) (hc : E.Controlled g Λ)

set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false


omit [ConnectedSpace Y] [T2Space Y] in
theorem extend_congr (hg : IsRiemannian I g) {f v : X → ℝ} (h : f =ᵐ[P.μ] v) :
    P.extend f =ᵐ[volumeMeasure hg] P.extend v := by
  have hh : P.extend f =ᵐ[(volumeMeasure hg).restrict (label S i).source] P.extend v := by
    refine (Weighted.Elliptic.chart_ae hg (Labels.label_atlas S i)
      (P := fun y => P.extend f y = P.extend v y)).mpr ?_
    have he := (ae_restrict_iff' P.O.isOpen.measurableSet).mp h
    filter_upwards [ae_restrict_of_ae he,ae_restrict_mem (label S i).open_target.measurableSet]
      with x hx h'
    by_cases hm : x ∈ (P.O : Set X)
    · rw [P.extend_symm _ hm,P.extend_symm _ hm,hx hm]
    · have hp : (label S i).symm x ∉ P.patch := by
        intro h
        have hv := h.2
        rw [mem_preimage,(label S i).right_inv h'] at hv
        exact hm hv
      rw [P.extend_off _ hp,P.extend_off _ hp]
  filter_upwards [(ae_restrict_iff' (label S i).open_source.measurableSet).mp hh] with y hy
  by_cases hm : y ∈ (label S i).source
  · exact hy hm
  · have hp : y ∉ P.patch := fun h => hm h.1
    rw [P.extend_off _ hp,P.extend_off _ hp]

omit [ConnectedSpace Y] [T2Space Y] in
theorem extend_measurable (hg : IsRiemannian I g) {f : X → ℝ} (hf : Measurable f) :
    AEStronglyMeasurable (P.extend f) (volumeMeasure hg) := by
  rw [extend,aestronglyMeasurable_indicator_iff P.patch_open.measurableSet]
  exact (hf.comp_aemeasurable
    (((label S i).continuousOn.mono P.patch_source).aemeasurable P.patch_open.measurableSet)).aestronglyMeasurable

include hc in
omit [ConnectedSpace Y] [T2Space Y] in
theorem extend_norm (hg : IsRiemannian I g) (f : X → ℝ) (q : ℝ≥0∞) :
    eLpNorm (P.extend f) q (volumeMeasure hg) ≤
      ENNReal.ofReal (Λ ^ (3/(2*q.toReal))) * eLpNorm f q P.μ := by
  have hh := (((Labels.comparison S hc i).mono P.patch_source).scalar hg
    (Labels.label_atlas S i) P.patch_open.measurableSet.nullMeasurableSet (f ∘ label S i) q).1
  rw [P.patch_image] at hh
  rw [extend,eLpNorm_indicator_eq_eLpNorm_restrict P.patch_open.measurableSet]
  refine hh.trans_eq (congrArg (_ * ·) (eLpNorm_congr_ae ?_))
  filter_upwards [ae_restrict_mem P.O.isOpen.measurableSet] with x hx
  simp only [Function.comp_apply,(label S i).right_inv (P.subset_target hx)]

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem cap (γ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ P.patch, D.core.w y ^ γ ≤ B := by
  have hm := P.compact.image_of_continuousOn
    ((label S i).continuousOn_symm.mono P.closed_target)
  have hc : Continuous (fun y => D.core.w y ^ γ) :=
    D.core.w_smooth.continuous.rpow_const (fun y => Or.inl (D.core.w_pos y).ne')
  obtain ⟨B,hB⟩ := hm.bddAbove_image hc.continuousOn
  refine ⟨max 0 B,le_max_left _ _,fun y hy => le_trans ?_ (le_max_right _ _)⟩
  exact hB ⟨y,⟨label S i y,P.subset hy.2,(label S i).left_inv hy.1⟩,rfl⟩

include hc in
theorem source_bound (δ : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : Lp ℝ 4 P.μ, d.atlas.MemY δ (P.extend f) ∧
      d.atlas.yNorm δ (P.extend f) ≤ C * ‖f‖ₑ := by
  let γ := -(δ-2)-3/2
  obtain ⟨B,hB,hb⟩ := P.cap D γ
  let l := ENNReal.ofReal (Λ ^ (3/(2*(2:ℝ≥0∞).toReal)))
  let r := ENNReal.ofReal (Λ ^ (3/(2*(4:ℝ≥0∞).toReal)))
  let t := P.μ univ ^ (1 / (2:ℝ≥0∞).toReal - 1 / (4:ℝ≥0∞).toReal)
  have ht : t < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top P.μ univ)
  let c := ENNReal.ofReal B * (l*t)
  have hC : c < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht)
  let M := D.core.sourceCost D.Λ (δ-2)
  have hM : M < ⊤ := D.core.sourceCost_finite _ _
  refine ⟨M*c+r,ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hM hC,ENNReal.ofReal_lt_top⟩,?_⟩
  intro f
  have hm := P.extend_measurable hg (Lp.stronglyMeasurable f).measurable
  have h₄ : eLpNorm (P.extend f) 4 d.atlas.μ ≤ r * ‖f‖ₑ := by
    rw [Lp.enorm_def]
    exact P.extend_norm hc hg f 4
  have h₂ : eLpNorm f 2 P.μ ≤ t * ‖f‖ₑ := by
    rw [Lp.enorm_def,mul_comm]
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (2:ℝ≥0∞) ≤ 4) (Lp.memLp f).1
  have hw (y) : ‖D.core.w y ^ γ * P.extend f y‖ ≤ B * ‖P.extend f y‖ := by
    by_cases hy : y ∈ P.patch
    · rw [norm_mul,Real.norm_of_nonneg (Real.rpow_pos_of_pos (D.core.w_pos y) γ).le]
      exact mul_le_mul_of_nonneg_right (hb y hy) (norm_nonneg _)
    · simp [P.extend_off f hy]
  have hu : eLpNorm (fun y => D.core.w y ^ γ * P.extend f y) 2 d.atlas.μ ≤ c * ‖f‖ₑ := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall hw) 2).trans ?_
    exact (mul_le_mul_right ((P.extend_norm hc hg f 2).trans
      (mul_le_mul_right h₂ _)) _).trans_eq (by unfold c l; ac_rfl)
  have hs : D.core.scalarNorm 0 (δ-2) (P.extend f) ≤ M*c * ‖f‖ₑ := by
    rw [mul_assoc]
    exact (d.atlas.source_bound (δ-2) hm).trans (mul_le_mul_right hu _)
  have hh := hs.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top hM hC) enorm_lt_top)
  refine ⟨⟨⟨d.atlas.scalar_local _ hm hh,hh⟩,hm,h₄.trans_lt (ENNReal.mul_lt_top
    ENNReal.ofReal_lt_top enorm_lt_top)⟩,?_⟩
  rw [add_mul]
  exact add_le_add hs h₄

end Curvature.Graph.Heights.Ball
