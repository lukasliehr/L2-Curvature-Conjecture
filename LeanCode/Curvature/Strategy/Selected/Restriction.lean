import Curvature.Dispersive.Phase.Regularity
import Curvature.Dispersive.Phase.Slab
import Curvature.Strategy.Framed.Labels
import Curvature.Strategy.Provisional.Slope

/-!
# Scalars and phases of a slab in the labels of its normal product

For `st:fd152-4:selected`. Along the product map F a smooth scalar φ of the slab has the normal
derivative, the slice gradient and the slope of its pullback `φ ∘ F` in the coordinate metric. A
function that is jointly smooth in the point and the angle becomes a jointly smooth family on
`[0,s] × ℝ³ × S²`, up to both caps.
-/

open Filter Module Set IsManifold Manifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse.Labels

open Angular (Space Sphere)
open Bel (ChartPoint ChartSpace)
open Harmonic (X)
open Optical.NormalData (Model)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} {F : ℝ × X → M} {s : ℝ}
    {h₀ : 0 < s} (P : NormalLapse.Product (V := X) I g (Time.Domain.closedInterval h₀) t F)
    (C : Connection.Setting I g t) {z : ChartPoint}

omit [IsManifold I ∞ M] in
include P in
/-- A jointly smooth function on the slab times the sphere is a jointly smooth family. -/
theorem param_smooth {u : M × Sphere → ℝ} (hu : SmoothScalar (I.prod (𝓡 2)) u) :
    Slab.SmoothParam Model (Icc 0 s) fun q : ℝ × Space × Sphere => u (F (q.1,q.2.1),q.2.2) := by
  refine Slab.SmoothParam.of_charts fun r hr y => ?_
  obtain ⟨x,θ⟩ := y
  have ha : F (r,x) ∈ (extChartAt I (F (r,x))).source := mem_extChartAt_source _
  obtain ⟨R,hR⟩ := P.chart ident ident_mem r hr x (mem_univ x) _ ha
  obtain ⟨G,D,hG⟩ := Dispersive.exists_rep hu ha θ
  let a : ℝ × Model → ChartPoint := fun q => (q.1,q.2.1)
  have hc : ContDiff ℝ ∞ a := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  let b : ℝ × Model → E × Angular.ChartPlane := fun q => (R.f (a q),q.2.2)
  have hb : ContDiffOn ℝ ∞ b (a ⁻¹' R.D) :=
    (R.smooth.comp hc.contDiffOn (mapsTo_preimage _ _)).prodMk
      (contDiff_snd.comp contDiff_snd).contDiffOn
  have ho : IsOpen (a ⁻¹' R.D) := R.isOpen.preimage hc.continuous
  let V : Set (ℝ × Model) := {q | q.2.2 ∈ (extChartAt (𝓡 2) θ).target}
  have hV : IsOpen V := (isOpen_extChartAt_target (I := 𝓡 2) θ).preimage
    (continuous_snd.comp continuous_snd)
  have he : R.f (r,x) = extChartAt I (F (r,x)) (F (r,x)) := R.agrees r hr x (mem_univ x) hR
  refine ⟨chartAt Model (x,θ),chart_mem_maximalAtlas _,mem_chart_source _ _,
    Slab.germ_iff.mpr ⟨((a ⁻¹' R.D) ∩ b ⁻¹' D) ∩ V,G ∘ b,
      (hb.continuousOn.isOpen_inter_preimage ho hG.isOpen).inter hV,⟨⟨hR,?_⟩,?_⟩,
      hG.smooth.comp (hb.mono fun _ hq => hq.1.1) fun _ hq => hq.1.2,fun q hq => ?_⟩⟩
  · change (R.f (r,x),_) ∈ D
    rw [he]
    exact hG.mem
  · exact mem_extChartAt_target (I := 𝓡 2) θ
  · obtain ⟨⟨hr',-⟩,⟨⟨hq₁,hq₂⟩,hq₃⟩⟩ := hq
    have h₁ : R.f (q.1,q.2.1) = extChartAt I (F (r,x)) (F (q.1,q.2.1)) :=
      R.agrees q.1 hr' q.2.1 (mem_univ _) hq₁
    have h₂ : F (q.1,q.2.1) ∈ (extChartAt I (F (r,x))).source :=
      R.maps q.1 hr' q.2.1 (mem_univ _) hq₁
    have h₃ := (extChartAt (𝓡 2) θ).map_target hq₃
    have h₄ := (extChartAt (𝓡 2) θ).right_inv hq₃
    have h₅ : (extChartAt I (F (r,x)) (F (q.1,q.2.1)),
        extChartAt (𝓡 2) θ ((extChartAt (𝓡 2) θ).symm q.2.2)) ∈ D := by
      rw [h₄,← h₁]
      exact hq₂
    have h₆ := hG.agrees _ h₂ _ h₃ h₅
    rw [h₄,← h₁] at h₆
    exact h₆

variable {φ : M → ℝ}

include P in
theorem scalar_diff (hφ : SmoothScalar I φ) (hz : z ∈ slab s) :
    DifferentiableWithinAt ℝ (fun y => φ (F y)) (slab s) z := by
  obtain ⟨f,U,ho,hU,hf,he⟩ := scalar_smooth P hφ z hz
  exact ((hf.contDiffAt (ho.mem_nhds hU)).differentiableAt (by simp)).differentiableWithinAt
    |>.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hU)))
      fun y hy => (he hy).symm) (he ⟨hz,hU⟩).symm

/-- The normal derivative of a smooth scalar, in the labels. -/
theorem rate_push (hφ : SmoothScalar I φ) (hz : z ∈ slab s) :
    (framed P C).product.rate z (fun y => φ (F y)) = mvfderiv I φ (F z) (normal I g t (F z)) := by
  rw [← Strategy.Provisional.time_rate _ hz (scalar_diff P hφ hz),scalar_deriv P hφ hz]
  exact congrArg _ (push_T P z)

/-- The slice gradient of a smooth scalar, in the labels. -/
theorem grad_push (hφ : SmoothScalar I φ) (hz : z ∈ slab s) :
    push I g t F z (0,(framed P C).product.grad z fun y => φ (F y)) =
      Coarea.sliceGradient I g t φ (F z) := by
  have hg := P.metric.toSmoothMetric
  have hd := scalar_diff P hφ hz
  refine (hg.invertible (F z)).injective (ContinuousLinearMap.ext fun w => ?_)
  obtain ⟨u,rfl⟩ := (push_bijective P hz).surjective w
  have h₁ : g (F z) (push I g t F z (0,(framed P C).product.grad z fun y => φ (F y)))
      (push I g t F z u) = (framed P C).metric z (0,_) u := (metric_push P hz _ _).symm
  have h₂ : g (F z) (normal I g t (F z)) (push I g t F z u) =
      (framed P C).metric z ((framed P C).T z) u := by
    rw [← push_T P z]
    exact (metric_push P hz _ _).symm
  have h₃ := Strategy.Provisional.deriv_split (framed P C) hz hd u
  rw [scalar_deriv P hφ hz] at h₃
  rw [h₁,Coarea.sliceGradient,map_add,map_smul,add_apply,smul_apply,hg.gradient_pairing,h₂,h₃,
    ← rate_push P C hφ hz,(framed P C).normal,(framed P C).metric_apply]
  simp only [smul_eq_mul]
  ring

/-- The slope of a smooth scalar, in the labels. -/
theorem slope_push (hφ : SmoothScalar I φ) (hz : z ∈ slab s) :
    (framed P C).product.length z ((framed P C).product.grad z fun y => φ (F y)) =
      Coarea.slope I g t φ (F z) := by
  rw [Coarea.slope,← grad_push P C hφ hz,← metric_push P (e := C.frame) hz]
  refine congrArg Real.sqrt ?_
  refine Eq.trans ?_ ((framed P C).metric_apply z _ _).symm
  simp only [mul_zero,zero_add]
  rfl

end Curvature.Optical.Lapse.Labels
