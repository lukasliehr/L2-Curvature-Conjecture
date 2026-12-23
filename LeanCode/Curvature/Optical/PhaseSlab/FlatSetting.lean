import Curvature.Optical.Buffer.LevelArea
import Curvature.Optical.NormalizedPhase.CutCharts.Coordinates
import Curvature.Optical.PhaseSlab.Faces
import Curvature.Optical.PhaseSlab.Flat
import Curvature.Optical.PhaseSlab.Incoming

/-!
# The flat model is a slab of the geometric setting

Remark `st:geometry-scope:flat`. The metric has constant coefficients, so its Ricci form and the
second forms of its slices vanish. Euclidean space is complete. Each section is parametrized by
`y ↦ (s-t)ω + Σ yᵢeᵢ` with area density one. The norm of `B` over every face is therefore
infinite.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.PhaseSlab.Flat

open Angular (Sphere Space planeAt ChartPlane)
open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)
open NormalizedPhase (join join_zero join_succ)
open Slab (side coord Germ)
open scoped NormalFoliation

local notation "R₂" => EuclideanSpace ℝ (Fin 2)
local notation "std" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "𝓢" => 𝓘(ℝ,Space)

variable {t₀ t₁ : ℝ} (h : t₀ < t₁)

section Curvature

theorem flat_metricIn (x : Space) (z : ℝ × Space) :
    (slab h).metricIn (chartAt Space x) z = ClosedData.productForm 1 (innerSL ℝ) := by
  have hc : (slab h).spatialIn (chartAt Space x) z = innerSL ℝ :=
    NormalSlab.coefficients_self _ x z.2
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [NormalSlab.metricIn_apply,hc,ClosedData.productForm_apply]
  rfl

theorem flat_vacuum : (slab h).Vacuum := by
  intro q
  let χ := chartAt Space q.2
  have hχ : χ ∈ maximalAtlas 𝓢 ∞ Space := chart_mem_maximalAtlas q.2
  have hq : q ∈ (NormalFoliation.box q.1 χ).source := by
    rw [NormalFoliation.box_source]
    exact ⟨mem_univ _,mem_chart_source Space q.2⟩
  have he : Atlas.coefficients (NormalFoliation.box q.1 χ) (slab h).ambient.metric
      =ᶠ[𝓝 (NormalFoliation.box q.1 χ q)] fun _ => ClosedData.productForm 1 (innerSL ℝ) := by
    filter_upwards [(NormalFoliation.box q.1 χ).open_target.mem_nhds
      ((NormalFoliation.box q.1 χ).map_source hq)] with w hw
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    refine ((slab h).ambient.box_formula q.1 hχ hw u v).trans ?_
    rw [← flat_metricIn h q.2 w]
    exact ((slab h).metricIn_apply χ w u v).symm
  ext v
  have hv := (slab h).ambient.ricci_inChart q.1 hχ hq (v 0) (v 1)
  rw [ricci_const he,zero_apply,zero_apply] at hv
  refine Eq.trans ?_ hv
  exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

theorem flat_cov (p : ℝ × Space) : (slab h).cov p (slab h).T = 0 := by
  have hΓ (z : ℝ × Space) : (slab h).ΓIn (chartAt Space p.2) z = 0 := by
    rw [NormalSlab.ΓIn,show (slab h).metricIn (chartAt Space p.2) =
      fun _ => ClosedData.productForm 1 (innerSL ℝ) from funext (flat_metricIn h p.2),
      fderivWithin_fun_const,Pi.zero_apply,koszul_zero,ContinuousLinearMap.comp_zero]
  have hr : rep (chartAt Space p.2) (slab h).T = fun _ => ((1:ℝ),(0:Space)) := by
    funext z
    refine Prod.ext ?_ ?_
    · change (1:ℝ)⁻¹ = 1
      exact inv_one
    · change (mfderiv 𝓢 𝓢 (chartAt Space p.2) ((chartAt Space p.2).symm z.2) :
        Space →L[ℝ] Space) 0 = 0
      exact map_zero _
  rw [NormalSlab.cov,NormalSlab.covIn,hr,hΓ,fderivWithin_fun_const,Pi.zero_apply]
  ext v <;> simp

theorem flat_second (p : ℝ × Space) : (slab h).k p = 0 := by
  ext u v
  rw [NormalSlab.k_apply,flat_cov,zero_apply,map_zero,zero_apply,neg_zero]
  rfl

theorem flat_maximal : (slab h).Maximal := fun p _ => by
  rw [NormalSlab.mean,flat_second,ContinuousLinearMap.comp_zero,map_zero]

theorem flat_complete (t : ℝ) (ht : t ∈ Icc t₀ t₁) :
    ((slab h).riemannian t ht).LengthComplete := by
  have hc := (((slab h).riemannian t ht).metric_comparison (one_pos (α := ℝ)) le_rfl
    fun x w => by
      change 1 * ‖w‖^2 ≤ ⟪w,w⟫ ∧ ⟪w,w⟫ ≤ 1 * ‖w‖^2
      rw [real_inner_self_eq_norm_sq,one_mul]
      exact ⟨le_rfl,le_rfl⟩).1
  intro u hu
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
  obtain ⟨n,hn⟩ := hu ε hε
  refine ⟨n,fun m hm k hk => ?_⟩
  have h1 := (hc (u m) (u k)).1
  rw [Real.sqrt_one,one_mul] at h1
  rw [dist_eq_norm]
  exact h1.trans_lt ((ENNReal.lt_ofReal_iff_toReal_lt (hn m hm k hk).ne_top).mp (hn m hm k hk))

/-- The Minkowski slab with the phase `t + x·ω` in the setting of `st:geometry-scope:setting`. -/
def setting (hl : t₁ - t₀ ≤ 1) : Setting t₀ t₁ Space Space where
  lt := h
  length := hl
  slab := slab h
  lapse := fun _ _ _ => le_rfl
  complete := flat_complete h
  vacuum := flat_vacuum h
  maximal := flat_maximal h
  phase := phase h

end Curvature

section Area

variable [MeasurableSpace Space] [BorelSpace Space] {t : ℝ} (θ : Sphere)

/-- The coordinates `(s,y) ↦ (s-t)ω + Σ yᵢeᵢ`. -/
private def planeChart (b : OrthonormalBasis (Fin 3) ℝ Space) (t : ℝ) (θ : Sphere) :
    (ℝ × R₂) ≃ₘ[ℝ] Space where
  toFun z := b.repr.symm (join z) - t • (θ : Space)
  invFun x := join.symm (b.repr (x + t • (θ : Space)))
  left_inv z := by simp
  right_inv x := by simp
  contMDiff_toFun := ((b.repr.symm.contDiff.comp join.contDiff).sub contDiff_const).contMDiff
  contMDiff_invFun := (join.symm.contDiff.comp
    (b.repr.contDiff.comp (contDiff_id.add contDiff_const))).contMDiff

/-- Every section of the flat phase has infinite area. -/
theorem flat_section (ht : t ∈ Icc t₀ t₁) (s : ℝ) : sectionArea (phase h) t s θ univ = ⊤ := by
  obtain ⟨b,hb⟩ := exists_adapted θ
  let e := planeChart b t θ
  have he (z : ℝ × R₂) : (phase h).u (t,e z,θ) = z.1 := by
    change t + ⟪b.repr.symm (join z) - t • (θ : Space),(θ : Space)⟫ = z.1
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,← hb,
      real_inner_comm,← b.repr_apply_apply,LinearIsometryEquiv.apply_symm_apply,join_zero]
    ring
  have hd (y : R₂) (w : R₂) : fderiv ℝ (fun y => e (s,y)) y w = b.repr.symm (join (0,w)) := by
    let L : R₂ →L[ℝ] Space := (b.repr.symm.toContinuousLinearEquiv : Space →L[ℝ] Space).comp
      ((join : (ℝ × R₂) →L[ℝ] Space).comp (.inr ℝ ℝ R₂))
    have hL : HasFDerivAt (fun y => L y + (b.repr.symm (join (s,0)) - t • (θ : Space))) L y :=
      L.hasFDerivAt.add_const _
    have hf : (fun y => e (s,y)) =
        fun y => L y + (b.repr.symm (join (s,0)) - t • (θ : Space)) := by
      funext y
      change b.repr.symm (join (s,y)) - t • (θ : Space) =
        b.repr.symm (join (0,y)) + (b.repr.symm (join (s,0)) - t • (θ : Space))
      rw [show ((s,y) : ℝ × R₂) = (0,y) + (s,0) by simp,map_add,map_add]
      abel
    rw [hf,hL.fderiv]
    rfl
  have hj (w w' : R₂) : ⟪join (0,w),join (0,w')⟫ = ⟪w,w'⟫ := by
    rw [PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_succ]
    simp only [join_zero,join_succ,inner_zero_left,zero_add]
  have hm (y : R₂) : Buffer.areaMatrix ((slab h).h t) (fun y => e (s,y)) univ std y = 1 := by
    ext i k
    rw [Buffer.areaMatrix_apply,hd,hd]
    change ⟪b.repr.symm (join (0,std i)),b.repr.symm (join (0,std k))⟫ = _
    rw [LinearIsometryEquiv.inner_map_map,hj,Matrix.one_apply]
    exact orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal i k
  have hy : Measurable fun y => e (s,y) :=
    (e.contMDiff.continuous.comp (Continuous.prodMk_right s)).measurable
  rw [sectionArea_eq (phase h) ht (mem_univ θ),Buffer.level_area _ e he s,
    Measure.map_apply hy .univ,preimage_univ]
  simp only [hm,Matrix.det_one,Real.sqrt_one,ENNReal.ofReal_one]
  rw [withDensity_apply _ .univ,lintegral_one,Measure.restrict_univ]
  exact measure_univ_of_isAddLeftInvariant _

theorem flat_face_area (s : ℝ) : face (phase h) s θ univ = ⊤ := by
  rw [← lintegral_one,lintegral_face (phase h) measurable_const]
  simp only [lintegral_one]
  change ∫⁻ t in Icc t₀ t₁, sectionArea (phase h) t s θ univ = ⊤
  rw [setLIntegral_congr_fun (g := fun _ => ⊤) measurableSet_Icc fun t ht => flat_section h θ ht s,
    setLIntegral_const]
  refine ENNReal.top_mul ?_
  change volume (Icc t₀ t₁) ≠ 0
  rw [Real.volume_Icc]
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne'

/-- `‖B‖_{L²(H_s)} = ∞` on every face. -/
theorem flat_norm (s : ℝ) :
    eLpNorm (fun p => length₂ ((slab h).slice p) (normalH (phase h) p θ)) 2 (face (phase h) s θ) =
      ⊤ := by
  have he : (fun p => length₂ ((slab h).slice p) (normalH (phase h) p θ))
      =ᵐ[face (phase h) s θ] fun _ => √2 := by
    filter_upwards [face_ae (phase h) (mem_univ θ) s] with p hp
    exact flat_length h hp.1
  have h0 : face (phase h) s θ ≠ 0 := fun h0 => by
    have := flat_face_area h θ s
    rw [h0] at this
    exact ENNReal.zero_ne_top this
  rw [eLpNorm_congr_ae he,eLpNorm_const _ (by norm_num) h0,flat_face_area,ENNReal.top_rpow_of_pos
    (by norm_num)]
  exact ENNReal.mul_top (by simp)

end Area

end Curvature.Optical.PhaseSlab.Flat
