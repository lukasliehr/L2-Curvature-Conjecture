import Curvature.Optical.NormalizedPhase.RayEquations

/-!
# The angular Gram derivative

Lemma `st:fd119-1:gram-equation`. The coefficient forms are smooth in a chart of the angles,
and their norms are roots of contractions, so the norms are continuous on
`I × ℝ³ × S²`. The derivative of G is the metric product rule for the fields `W_v`, where the
L-term of `D_LW_v` is orthogonal to the screen.
-/

open Filter Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology Matrix.Norms.L2Operator
open scoped RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.NormalizedPhase

open Angular (Sphere Space ChartPlane planeAt)
open NormalData (Event Family Model)
open AngularGeometry (Patch LocalMetric LocalOptics Jet dot)
open Dispersive (angularD velocity)
open Chart (Form Lin)

variable {τ m : ℝ} {I : Set ℝ} {P : Product τ m I} {U : Family}

/-- Continuity on the product with the sphere from continuity in the charts of the angles. -/
theorem Product.continuous_of_charts {F : Type*} [TopologicalSpace F] {f : Event → Sphere → F}
    (hf : ∀ θ, ContinuousOn (fun q : Event × ChartPlane => f q.1 (angle θ q.2)) (P.patch θ).R) :
    ContinuousOn (fun z : Event × Sphere => f z.1 z.2) (P.slab ×ˢ univ) := by
  rintro ⟨p,θ⟩ ⟨hp,_⟩
  let S := (extChartAt (𝓡 2) θ).source
  have hs : univ ×ˢ S ∈ 𝓝 (p,θ) :=
    (isOpen_univ.prod (isOpen_extChartAt_source (I := 𝓡 2) θ)).mem_nhds
      ⟨mem_univ _,mem_extChartAt_source θ⟩
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin (t := P.slab ×ˢ S) ?_ ?_
  · have hc : ContinuousOn (fun z : Event × Sphere => (z.1,extChartAt (𝓡 2) θ z.2)) (P.slab ×ˢ S) :=
      continuousOn_fst.prodMk ((continuousOn_extChartAt θ).comp continuousOn_snd fun _ hz => hz.2)
    have hh := (hf θ).comp hc fun z hz => (P.mem_patch θ).mpr
      ⟨hz.1,(extChartAt (𝓡 2) θ).map_source hz.2⟩
    refine (hh.congr fun z hz => ?_) _ ⟨hp,mem_extChartAt_source θ⟩
    exact congrArg (f z.1) ((extChartAt (𝓡 2) θ).left_inv hz.2).symm
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hs,self_mem_nhdsWithin] with z hz hz'
    exact ⟨hz'.1,hz.2⟩

theorem Product.smooth_inverse : ContDiffOn ℝ ∞ (fun p => (P.h p).inverse) P.slab :=
  fun p hp => (P.h_invertible hp).contDiffAt_map_inverse.comp_contDiffWithinAt p (P.smooth_h p hp)

namespace Phase

variable (h : Phase P U) (θ : Sphere)
include h

local notation "O" => optics h θ

theorem smooth_proj : (P.patch θ).Smooth fun q => ((O).jet q).proj := by
  have hg := (P.localMetric θ).smooth_metric
  have hT := LocalOptics.smooth_Tq (P := O)
  have hN := LocalOptics.smooth_N (P := O)
  exact ((Patch.Smooth.const _).add ((hg.flip.apply hT).smulRight hT)).sub
    ((hg.flip.apply hN).smulRight hN)

theorem smooth_jet_kappa : (P.patch θ).Smooth fun q => ((O).jet q).kappa :=
  ((h.smooth_k θ).apply (LocalOptics.smooth_N (P := O))).comp (h.smooth_proj θ)

theorem smooth_jet_U : (P.patch θ).Smooth fun q => ((O).jet q).U :=
  (h.smooth_jet_kappa θ).sub ((LocalOptics.smooth_logn (P := O)).D.comp (h.smooth_proj θ))

theorem smooth_jet_zeta : (P.patch θ).Smooth fun q => ((O).jet q).zeta :=
  (h.smooth_jet_kappa θ).add ((LocalOptics.smooth_logb (P := O)).D.comp (h.smooth_proj θ))

theorem smooth_jet_chi : (P.patch θ).Smooth fun q => ((O).jet q).chi := by
  have hD : (P.patch θ).Smooth fun q => ((O).jet q).DL :=
    (P.localMetric θ).smooth_cov (LocalOptics.smooth_L (P := O))
  exact (((P.localMetric θ).smooth_metric.comp (hD.comp (h.smooth_proj θ))).flip.comp
    (h.smooth_proj θ)).flip

/-! ### The coefficients of the definition in the chart -/

theorem smooth_d : (P.patch θ).Smooth fun q => P.d U q.1 (angle θ q.2) :=
  (h.smooth_jet_d θ).congr fun q hq => by
    dsimp only
    rw [h.optics_jet θ hq,P.jet_d U _ ((P.mem_patch θ).mp hq).1]

theorem smooth_kappa : (P.patch θ).Smooth fun q => P.kappa U q.1 (angle θ q.2) :=
  ((h.smooth_jet_kappa θ).comp (.const (.inr ℝ ℝ Space))).congr fun q hq => by
    refine ContinuousLinearMap.ext fun X => ?_
    dsimp only
    rw [h.optics_jet θ hq]
    exact (P.jet_kappa U _ ((P.mem_patch θ).mp hq).1 (0,X)).symm

theorem smooth_kappaBar : (P.patch θ).Smooth fun q => P.kappaBar U q.1 (angle θ q.2) :=
  ((h.smooth_jet_U θ).comp (.const (.inr ℝ ℝ Space))).congr fun q hq => by
    refine ContinuousLinearMap.ext fun X => ?_
    dsimp only
    rw [h.optics_jet θ hq]
    exact (P.jet_U U _ ((P.mem_patch θ).mp hq).1 (0,X)).symm

theorem smooth_zeta : (P.patch θ).Smooth fun q => P.zeta U q.1 (angle θ q.2) :=
  ((h.smooth_jet_zeta θ).comp (.const (.inr ℝ ℝ Space))).congr fun q hq => by
    refine ContinuousLinearMap.ext fun X => ?_
    dsimp only
    rw [h.optics_jet θ hq]
    exact (P.jet_zeta U _ ((P.mem_patch θ).mp hq).1 (0,X)).symm

theorem smooth_chi : (P.patch θ).Smooth fun q => P.chi U q.1 (angle θ q.2) :=
  (((h.smooth_jet_chi θ).comp (.const (.inr ℝ ℝ Space))).flip.comp
    (.const (.inr ℝ ℝ Space))).flip.congr fun q hq => by
    refine ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext fun Y => ?_
    dsimp only
    rw [h.optics_jet θ hq]
    exact (P.jet_chi U _ ((P.mem_patch θ).mp hq).1 (0,X) (0,Y)).symm

omit h in
theorem continuous_dualNorm {α : Event → Sphere → Lin Space ℝ}
    (hα : (P.patch θ).Smooth fun q => α q.1 (angle θ q.2)) :
    ContinuousOn (fun q : Event × ChartPlane => P.dualNorm q.1 (angle θ q.2) α) (P.patch θ).R :=
  (hα.apply ((Patch.Smooth.lift (P := P.patch θ)
    (Product.smooth_inverse.mono inter_subset_left)).apply hα)).continuousOn.sqrt

theorem continuous_chiNorm :
    ContinuousOn (fun q : Event × ChartPlane => P.chiNorm U q.1 (angle θ q.2)) (P.patch θ).R := by
  have hi : (P.patch θ).Smooth fun q => (P.h q.1).inverse :=
    .lift (Product.smooth_inverse.mono inter_subset_left)
  have hh : (P.patch θ).Smooth fun q => P.h q.1 := .lift (P.smooth_h.mono inter_subset_left)
  have hF := hi.comp (h.smooth_chi θ)
  have hs := hi.comp ((hh.comp hF).flip.comp hF).flip
  exact ((hs.map (Chart.traceL (E := Space)).contDiff).continuousOn).sqrt

omit θ in
/-- First part of `st:fd119-1:gram-equation`, jointly in the point and the angle. -/
theorem continuous_norms :
    ContinuousOn (fun z : Event × Sphere => |P.d U z.1 z.2|) (P.slab ×ˢ univ) ∧
    ContinuousOn (fun z : Event × Sphere => P.chiNorm U z.1 z.2) (P.slab ×ˢ univ) ∧
    ContinuousOn (fun z : Event × Sphere => P.dualNorm z.1 z.2 (P.zeta U)) (P.slab ×ˢ univ) ∧
    ContinuousOn (fun z : Event × Sphere => P.dualNorm z.1 z.2 (P.kappaBar U)) (P.slab ×ˢ univ) :=
  ⟨Product.continuous_of_charts (f := fun p θ => |P.d U p θ|)
      fun θ => (h.smooth_d θ).continuousOn.abs,
    Product.continuous_of_charts h.continuous_chiNorm,
    Product.continuous_of_charts (f := fun p θ => P.dualNorm p θ (P.zeta U))
      fun θ => continuous_dualNorm θ (h.smooth_zeta θ),
    Product.continuous_of_charts (f := fun p θ => P.dualNorm p θ (P.kappaBar U))
      fun θ => continuous_dualNorm θ (h.smooth_kappaBar θ)⟩

end Phase

/-! ### The derivative of G -/

namespace Phase

variable (h : Phase P U) {p : Event} (hp : p ∈ P.slab) (θ : Sphere)
include h hp

theorem chi_symm (X Y : Space) : P.chi U p θ X Y = P.chi U p θ Y X := by
  have hc := (h.laws θ hp).chi_symm (0,X) (0,Y)
  rwa [P.jet_chi U θ hp,P.jet_chi U θ hp] at hc

/-- The pairing of `D_LW_v` with a screen vector. -/
theorem along_pair (v : planeAt θ) {Y : Space} (hY : Y ∈ P.screen U p θ) :
    P.metric p (P.cov (P.Wfield U θ v) p (P.L U p θ)) (0,Y) =
      -P.chi U p θ (P.W U p θ v) Y - P.d U p θ * P.h p (P.W U p θ v) Y := by
  have h1 : P.metric p (0,P.sharp U p θ (P.chi U p θ (P.W U p θ v))) (0,Y) =
      P.chi U p θ (P.W U p θ v) Y := by
    rw [P.slice_pair,(h.sharp_screen hp θ _).2 Y hY]
  have h2 : P.metric p (P.Wfield U θ v p) (0,Y) = P.h p (P.W U p θ v) Y := P.slice_pair p _ _
  have h3 : P.metric p (P.L U p θ) (0,Y) = 0 := by
    rw [P.metric_apply,Product.L_eq]
    have hz : P.h p (P.V U p θ) Y = 0 := hY
    simp [hz]
  rw [h.along_W hp θ v]
  simp only [map_sub,map_neg,map_smul,sub_apply,neg_apply,smul_apply,smul_eq_mul]
  rw [h1,h2,h3]
  ring

/-- Second part of `st:fd119-1:gram-equation`. -/
theorem along_G (v w : planeAt θ) : P.along U p θ (fun q => P.G U q θ v w) =
    -2 * P.chi U p θ (P.W U p θ v) (P.W U p θ w) - 2 * P.d U p θ * P.G U p θ v w := by
  have hf (v : planeAt θ) : (P.patch θ).Smooth fun q => P.Wfield U θ v q.1 :=
    .lift ((contDiffOn_const.prodMk (h.smooth_W θ v)).mono inter_subset_left)
  have hc := LocalMetric.compatible (P := P.localMetric θ) (hf v) (hf w) (mem_center hp θ)
    (P.L U p θ)
  have he : (fun q => P.metric q (P.Wfield U θ v q) (P.Wfield U θ w q)) =
      fun q => P.G U q θ v w := funext fun q => P.slice_pair q _ _
  have hl : fderivWithin ℝ (fun q => P.metric q (P.Wfield U θ v q) (P.Wfield U θ w q))
      P.slab p (P.L U p θ) =
        P.metric p (P.cov (P.Wfield U θ v) p (P.L U p θ)) (0,P.W U p θ w) +
          P.metric p (0,P.W U p θ v) (P.cov (P.Wfield U θ w) p (P.L U p θ)) := hc
  rw [he,P.metric_symm hp (0,P.W U p θ v),h.along_pair hp θ v (h.W_screen hp θ w),
    h.along_pair hp θ w (h.W_screen hp θ v),h.chi_symm hp θ (P.W U p θ w),
    P.h_symm hp (P.W U p θ w)] at hl
  rw [Product.along,hl,Product.G_apply]
  ring

omit h in
/-- Third part of `st:fd119-1:gram-equation`. -/
theorem chi_le (v : planeAt θ) :
    |P.chi U p θ (P.W U p θ v) (P.W U p θ v)| ≤ P.chiNorm U p θ * P.G U p θ v v := by
  have hf := form_le (P.h_invertible hp) (P.h_symm hp) (P.h_pos hp) (P.chi U p θ)
    (P.W U p θ v) (P.W U p θ v)
  rwa [mul_assoc,Real.mul_self_sqrt (P.h_nonneg hp _)] at hf

end Phase

end Curvature.Optical.NormalizedPhase
