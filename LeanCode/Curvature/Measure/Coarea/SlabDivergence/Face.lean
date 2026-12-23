import Curvature.Measure.Coarea.SlabDivergence.Chart
import Curvature.Measure.Coarea.SlabDivergence.Density
import Curvature.Measure.Coarea.Temporal.Measures

/-!
# The coordinate flux at a cap

Step 3 of `st:coarea:slab-divergence`. In a boundary chart over a cap the
clock has the differential `k dz₀`, with `k > 0` at the lower and `k < 0` at
the upper cap. With the density formula the coordinate flux of the field
`V` is `±n V(t)` times the density of the cap.
-/

open Filter Set Manifold Module IsManifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
noncomputable section

namespace Curvature.Coarea

open Harmonic (X)
open TimeCut (pack)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

/-- A boundary chart in which a level is the face `z₀ = 0` over the chart `χ`. -/
structure FaceChart {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 4) N]
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace X Q] (τ : N → ℝ) (l : Q → N) (r : ℝ) (a : N)
    (χ : OpenPartialHomeomorph Q X) : Prop where
  atlas : χ ∈ maximalAtlas S ∞ Q
  source : χ.source = l ⁻¹' (extChartAt R a).source
  flat : ∀ q ∈ χ.source, extChartAt R a (l q) = pack (0,χ q)
  face : ∀ z ∈ (extChartAt R a).source, extChartAt R a z 0 = 0 → τ z = r

namespace TemporalSlab

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 4) N]
    [IsManifold R ∞ N] {G : BilinearField R N} {K : Time.Domain} {τ : N → ℝ} {Q : K → Type*}
    [∀ s, TopologicalSpace (Q s)] [∀ s, ChartedSpace X (Q s)] [∀ s, IsManifold S ∞ (Q s)]
    {l : ∀ s, Q s → N} (h : TemporalSlab (V := X) R G K τ Q l) {s : K} {a : N}
    {χ : OpenPartialHomeomorph (Q s) X} (c : FaceChart τ (l s) s.val a χ) {y : X}
    (hy : y ∈ χ.target)

include c hy

omit [IsManifold R ∞ N] [∀ s, IsManifold S ∞ (Q s)] in
theorem face_source : l s (χ.symm y) ∈ (extChartAt R a).source := by
  have hq := χ.map_target hy
  rw [c.source] at hq
  exact hq

include h

omit [∀ s, IsManifold S ∞ (Q s)] in
theorem face_param : MDifferentiableAt S R (l s ∘ χ.symm) y ∧
    (∀ u : X, chartD R a (l s (χ.symm y)) (mfderiv S R (l s ∘ χ.symm) y u) = pack (0,u)) ∧
    ∀ u : X, mvfderiv R τ (l s (χ.symm y)) (mfderiv S R (l s ∘ χ.symm) y u) = 0 := by
  have hχ : MDifferentiableAt S S χ.symm y :=
    ((contMDiffOn_symm_of_mem_maximalAtlas c.atlas).contMDiffAt
      (χ.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt S R (l s ∘ χ.symm) y :=
    ((h.smooth s).mdifferentiable (by simp) _).comp y hχ
  have hp := face_source c hy
  refine ⟨hf,fun u => ?_,fun u => ?_⟩
  · have hd : MDifferentiableAt R 𝓘(ℝ,TimeCut.Model) (extChartAt R a) (l s (χ.symm y)) :=
      mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hp)
    have he : extChartAt R a ∘ (l s ∘ χ.symm) =ᶠ[𝓝 y] fun y => pack (0,y) := by
      filter_upwards [χ.open_target.mem_nhds hy] with z hz
      rw [Function.comp_apply,Function.comp_apply,c.flat _ (χ.map_target hz),χ.right_inv hz]
    have h₁ := mfderiv_comp_apply y hd hf u
    rw [he.mfderiv_eq,mfderiv_eq_fderiv] at h₁
    have h₂ : HasFDerivAt (fun y : X => pack (0,y))
        (pack.toContinuousLinearMap.comp (.inr ℝ ℝ X)) y :=
      (pack.toContinuousLinearMap.comp (.inr ℝ ℝ X)).hasFDerivAt
    rw [h₂.fderiv] at h₁
    exact h₁.symm
  · have h₁ := mfderiv_comp_apply y (h.clock.mdifferentiable one_ne_zero _) hf u
    have he : τ ∘ (l s ∘ χ.symm) = fun _ => s.val := funext fun z => h.level s _
    rw [he,mfderiv_const] at h₁
    exact h₁.symm

omit [∀ s, IsManifold S ∞ (Q s)] in
/-- The differential of the clock at a cap. -/
theorem clock_differential : ∃ k : ℝ, k ≠ 0 ∧
    (∀ v, mvfderiv R τ (l s (χ.symm y)) v = k * chartD R a (l s (χ.symm y)) v 0) ∧
    (IsLeast K.carrier s.val → 0 < k) ∧ (IsGreatest K.carrier s.val → k < 0) := by
  let p := l s (χ.symm y)
  obtain ⟨-,h₁,h₂⟩ := h.face_param c hy
  have hp : p ∈ (extChartAt R a).source := face_source c hy
  have hD := chartD_invertible R hp
  obtain ⟨e,he⟩ := hD.surjective (pack (1,0))
  let k := mvfderiv R τ p e
  let L : X → TangentSpace R p := fun u => mfderiv S R (l s ∘ χ.symm) y u
  have h₁' (u : X) : chartD R a p (L u) = pack (0,u) := h₁ u
  have h₂' (u : X) : mvfderiv R τ p (L u) = 0 := h₂ u
  have hk (v : TangentSpace R p) : mvfderiv R τ p v = k * chartD R a p v 0 := by
    let z := pack.symm (chartD R a p v)
    have hv : v = z.1 • e + L z.2 := by
      apply hD.injective
      rw [map_add,map_smul,he,h₁',← map_smul,← map_add,Prod.smul_mk,Prod.mk_add_mk,smul_zero,
        zero_add,add_zero,smul_eq_mul,mul_one]
      exact (pack.apply_symm_apply _).symm
    have hz : chartD R a p v 0 = z.1 := rfl
    conv_lhs => rw [hv]
    rw [map_add,map_smul,h₂',add_zero,smul_eq_mul,mul_comm,hz]
  have hk₀ : k ≠ 0 := by
    intro h₀
    obtain ⟨v,hv⟩ := h.dt_surjective p 1
    rw [hk,h₀,zero_mul] at hv
    exact zero_ne_one hv
  let F := τ ∘ (extChartAt R a).symm
  let x := extChartAt R a p
  have hx : x ∈ (extChartAt R a).target := (extChartAt R a).map_source hp
  have hτ : MDifferentiableAt R 𝓘(ℝ,ℝ) τ p := h.clock.mdifferentiable one_ne_zero p
  have hF : HasFDerivWithinAt F (fderivWithin ℝ F (extChartAt R a).target x)
      (extChartAt R a).target x := by
    have hc : ContDiffOn ℝ 1 F (extChartAt R a).target :=
      contMDiffOn_iff_contDiffOn.mp (h.clock.comp_contMDiffOn (contMDiffOn_extChartAt_symm _))
    exact (hc.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
  have hk' : fderivWithin ℝ F (extChartAt R a).target x (pack (1,0)) = k := by
    rw [← he]
    exact Current.scalar_entry_deriv_at hτ hp e
  have hFx : F x = s.val := by
    change τ ((extChartAt R a).symm (extChartAt R a p)) = _
    rw [(extChartAt R a).left_inv hp]
    exact h.level s _
  obtain ⟨δ,hδ,hs⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Icc 0 δ, x + r • pack (1,0) ∈
      (extChartAt R a).target := by
    have ht : Tendsto (fun r : ℝ => x + r • pack (1,0)) (𝓝[≥] 0) (𝓝[range R] x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have hc : Continuous fun r : ℝ => x + r • pack (1,0) := by fun_prop
        have := hc.tendsto 0
        rw [zero_smul,add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have h₀ : 0 ≤ x 0 := by
          have := extChartAt_target_subset_range (I := R) a hx
          rwa [range_modelWithCornersEuclideanHalfSpace] at this
        rw [range_modelWithCornersEuclideanHalfSpace]
        change 0 ≤ x 0 + r * pack (1,0) 0
        rw [pack_zero,mul_one]
        exact add_nonneg h₀ hr
    exact mem_nhdsGE_iff_exists_Icc_subset.mp (ht (extChartAt_target_mem_nhdsWithin_of_mem hx))
  have hcone : δ • pack (1,0) ∈ posTangentConeAt (extChartAt R a).target x := by
    refine mem_posTangentConeAt_of_segment_subset fun z hz => ?_
    rw [segment_eq_image'] at hz
    obtain ⟨θ,hθ,rfl⟩ := hz
    simp only [add_sub_cancel_left,smul_smul]
    exact hs _ ⟨mul_nonneg hθ.1 hδ.le,mul_le_of_le_one_left hδ.le hθ.2⟩
  refine ⟨k,hk₀,hk,fun hl => lt_of_le_of_ne ?_ hk₀.symm,fun hu => lt_of_le_of_ne ?_ hk₀⟩
  · have hm : IsLocalMinOn F (extChartAt R a).target x := by
      refine Filter.Eventually.of_forall fun z => ?_
      rw [hFx]
      exact hl.2 (h.values _)
    have := hm.hasFDerivWithinAt_nonneg hF hcone
    rw [map_smul,hk',smul_eq_mul] at this
    exact nonneg_of_mul_nonneg_right this hδ
  · have hm : IsLocalMaxOn F (extChartAt R a).target x := by
      refine Filter.Eventually.of_forall fun z => ?_
      rw [hFx]
      exact hu.2 (h.values _)
    have := hm.hasFDerivWithinAt_nonpos hF hcone
    rw [map_smul,hk',smul_eq_mul] at this
    exact nonpos_of_mul_nonpos_right this hδ

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b₀ : OrthonormalBasis ι ℝ TimeCut.Model) (b : OrthonormalBasis κ ℝ X)

omit [∀ s, IsManifold 𝓘(ℝ,X) ∞ (Q s)] in
/-- The first component of the flux density at a cap. -/
theorem face_flux (V : ∀ p : N, TangentSpace R p) : ∃ k : ℝ, k ≠ 0 ∧
    (IsLeast K.carrier s.val → 0 < k) ∧ (IsGreatest K.carrier s.val → k < 0) ∧
    k * chartFlux b₀ G V a (pack (0,y)) 0 = |k| * (lapse R G τ (l s (χ.symm y)) *
      mvfderiv R τ (l s (χ.symm y)) (V (l s (χ.symm y))) *
        metricDensity b (Atlas.coefficients χ (inducedField S R (l s) G) y)) := by
  let p := l s (χ.symm y)
  obtain ⟨hf,h₁,h₂⟩ := h.face_param c hy
  have hp : p ∈ (extChartAt R a).source := face_source c hy
  have hD := chartD_invertible R hp
  obtain ⟨k,hk₀,hk,hl,hu⟩ := h.clock_differential c hy
  refine ⟨k,hk₀,hl,hu,?_⟩
  have hx : extChartAt R a p = pack (0,y) := by
    rw [c.flat _ (χ.map_target hy),χ.right_inv hy]
  have hg := h.metric.toSmoothMetric
  let B := chartMetric R G a (extChartAt R a p)
  let w := chartD R a p (gradient R G τ p)
  have hB (u v : TangentSpace R p) : B (chartD R a p u) (chartD R a p v) = G p u v :=
    chartMetric_map R G hp u v
  have hw (u : TimeCut.Model) : B w u = k * (TemporalChart.split packIso u).1 := by
    obtain ⟨v,rfl⟩ := hD.surjective u
    rw [hB,hg.gradient_pairing,hk]
    rfl
  have hn := h.lapse_pos p
  have hq : B w w = -(lapse R G τ p ^ 2)⁻¹ := by
    rw [hB,lapse_sq (h.timelike p),inv_inv,neg_neg]
    rfl
  let L : X → TangentSpace R p := fun u => mfderiv S R (l s ∘ χ.symm) y u
  have hL (u : X) : (TemporalChart.split packIso).symm (0,u) = chartD R a p (L u) := (h₁ u).symm
  have hpos (u : X) (hu : u ≠ 0) : 0 < B ((TemporalChart.split packIso).symm (0,u))
      ((TemporalChart.split packIso).symm (0,u)) := by
    rw [hL,hB]
    refine h.spatial_positive (h₂ u) fun h₀ => hu ?_
    have h₃ : chartD R a p (L u) = pack (0,u) := h₁ u
    rw [h₀,map_zero] at h₃
    exact congrArg Prod.snd ((map_eq_zero_iff pack pack.injective).mp h₃.symm)
  have hd := cap_density b₀ b packIso (chartMetric_symm R hg.symm a _)
    (chartMetric_invertible R hp (hg.nondegenerate p)) hk₀ hn hw hq hpos
  have hc : pullForm ((TemporalChart.split packIso).symm.toContinuousLinearMap.comp
      (.inr ℝ ℝ X)) B = Atlas.coefficients χ (inducedField S R (l s) G) y := by
    have hχ : MDifferentiableAt S S χ.symm y :=
      ((contMDiffOn_symm_of_mem_maximalAtlas c.atlas).contMDiffAt
        (χ.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
    have hLv (u : X) : L u = mfderiv S R (l s) (χ.symm y) (mfderiv S S χ.symm y u) :=
      mfderiv_comp_apply y ((h.smooth s).mdifferentiable (by simp) _) hχ u
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change B ((TemporalChart.split packIso).symm (0,u))
      ((TemporalChart.split packIso).symm (0,v)) = _
    rw [hL,hL,hB,hLv,hLv]
    rfl
  rw [← hx,chartFlux_apply b₀ G V hp,hd,hc]
  change k * (_ * chartD R a p (V p) 0) = _
  rw [hk]
  ring

end TemporalSlab

end Curvature.Coarea
