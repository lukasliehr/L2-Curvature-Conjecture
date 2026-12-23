import Curvature.Optical.FixedFace.Traces.Local
import Curvature.Optical.Negative.Frame.Pair

/-!
# Signed fields in the chart expressions of an incoming face

For `st:fd109-3:face`. On the open cylinder the transport equation gives `Y = V`. The chart
expressions of the slice second form, of `V log n`, `TU` and `Tb` are therefore the signed fields of
the interior optical data. The derivative `Bb` is `2Tb - Lb` with `Lb = -bd`.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.FixedFace.Traces.Face

open Sharp (X)
open RaySup (strip)
open ClosedData (times includeInterior cylinder coords scalar)
open NormalFoliation (Data spaceL box box_atlas box_source box_apply box_deriv)
open Transported (OpenFace)
open Atlas (coefficients differential coefficients_apply)
open Chart (Form)
open scoped Curvature.NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {K S : ℝ}
    {a : Data (E := E) (times 0 S) M} (H : Face K S a) {z : ℝ × X}
    {χ : OpenPartialHomeomorph M E}

theorem lapse_pt (hz : z ∈ openStrip S) : a.lapseValue (H.pt z) = H.n z :=
  congrArg a.n (H.pt_include hz)

theorem pt_box (hz : z ∈ openStrip S) (χ : OpenPartialHomeomorph M E) :
    box (H.pt z).1 χ (H.pt z) = H.c χ z := by
  rw [box_apply]
  exact Prod.ext (H.pt_time hz) rfl

theorem pt_source (hx : H.x z ∈ χ.source) : H.pt z ∈ (box (H.pt z).1 χ).source := by
  rw [box_source]
  exact ⟨mem_univ _,hx⟩

theorem c_inner (hz : z ∈ openStrip S) : cylinder 0 S E ∈ 𝓝 (H.c χ z) :=
  prod_mem_nhds (Icc_mem_nhds hz.1.1 hz.1.2) univ_mem

variable (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hz : z ∈ openStrip S) (hx : H.x z ∈ χ.source)
include hz

theorem dx_inner (χ : OpenPartialHomeomorph M E) : H.dx χ z = fderiv ℝ (χ ∘ H.x) z :=
  fderivWithin_of_mem_nhds (strip_nhds hz)

include hχ hx

theorem x_smooth : ContDiffAt ℝ ∞ (χ ∘ H.x) z :=
  ((H.chart χ hχ z (openStrip_sub hz) hx).regular (openStrip_sub hz)).contDiffAt (strip_nhds hz)

/-- The differential of `Φ` in a slice chart. -/
theorem velocity_coords (v : ℝ × X) :
    (mfderiv 𝓘(ℝ,ℝ × X) 𝓘(ℝ,ℝ × E) H.pt z v : ℝ × E).1 = v.1 ∧
      differential hχ hx (mfderiv 𝓘(ℝ,ℝ × X) 𝓘(ℝ,ℝ × E) H.pt z v : ℝ × E).2 = H.dx χ z v := by
  let β := box (H.pt z).1 χ
  have hβ := box_atlas (H.pt z).1 hχ
  have hp := H.pt_source hx
  have he : β ∘ H.pt =ᶠ[𝓝 z] H.c χ := by
    filter_upwards [openStrip_open.mem_nhds hz] with w hw
    exact Prod.ext (H.pt_time hw) rfl
  have hd := (H.interior.smooth.contMDiffAt (openStrip_open.mem_nhds hz)).mdifferentiableAt
    (by simp)
  have hc := mfderiv_comp_apply z
    ((contMDiffAt_of_mem_maximalAtlas hβ hp).mdifferentiableAt (by simp)) hd v
  have hf : HasFDerivAt (H.c χ) ((ContinuousLinearMap.fst ℝ ℝ X).prod (H.dx χ z)) z := by
    rw [H.dx_inner hz]
    exact hasFDerivAt_fst.prodMk ((H.x_smooth hχ hz hx).differentiableAt (by simp)).hasFDerivAt
  rw [he.mfderiv_eq,mfderiv_eq_fderiv,hf.fderiv] at hc
  have hb := box_deriv (H.pt z).1 hχ hp (mfderiv 𝓘(ℝ,ℝ × X) 𝓘(ℝ,ℝ × E) H.pt z v)
  have h := hc.trans hb
  exact ⟨(congrArg (fun r : ℝ × E => r.1) h).symm,(congrArg (fun r : ℝ × E => r.2) h).symm⟩

/-- In the interior the transport equation gives `Y = V`. -/
theorem V_coords : differential hχ hx (H.optical.V (H.pt z) : ℝ × E).2 = H.Yc χ z := by
  have h := (H.velocity_coords hχ hz hx (1,0)).2
  have ht : mfderiv 𝓘(ℝ,ℝ × X) 𝓘(ℝ,ℝ × E) H.pt z (1,0) =
      a.lapseValue (H.pt z) • H.optical.L (H.pt z) := H.interior.transported z hz
  have hT : (a.T (H.pt z) : ℝ × E).2 = 0 := smul_zero _
  have hL : (H.optical.L (H.pt z) : ℝ × E).2 = (H.optical.V (H.pt z) : ℝ × E).2 := by
    change (a.T (H.pt z) : ℝ × E).2 + (H.optical.V (H.pt z) : ℝ × E).2 = _
    rw [hT,zero_add]
  rw [ht,H.lapse_pt hz] at h
  change differential hχ hx (H.n z • (H.optical.L (H.pt z) : ℝ × E).2) = _ at h
  rw [hL] at h
  let w : TangentSpace 𝓘(ℝ,E) (H.x z) := (H.optical.V (H.pt z) : ℝ × E).2
  have h' : H.n z • differential hχ hx w = H.dx χ z (1,0) :=
    ((differential hχ hx).map_smul (H.n z) w).symm.trans h
  change differential hχ hx w = _
  rw [Yc,← h',smul_smul,inv_mul_cancel₀ (H.n_pos (openStrip_sub hz)).ne',one_smul]

theorem Z_coords (v : X) :
    (H.interior.Z z v : ℝ × E).1 = 0 ∧
      differential hχ hx (H.interior.Z z v : ℝ × E).2 = H.Zc χ z v :=
  H.velocity_coords hχ hz hx (0,v)

/-- The slice second form in the chart. -/
theorem second_c (u v : TangentSpace 𝓘(ℝ,E) (H.x z)) :
    a.second (H.pt z).1 (H.x z) u v =
      H.kc χ z (differential hχ hx u) (differential hχ hx v) := by
  have hs : z.1 ∈ times 0 S := hz.1
  have hy := χ.map_source hx
  have h := a.second_inChart (H.pt z).1 hχ hs hy
  have he := (a.block (H.pt z).1 hχ).metric_evolution (z := H.c χ z) ⟨hs,hy⟩
    (differential hχ hx u) (differential hχ hx v)
  have hv := DFunLike.congr_fun (DFunLike.congr_fun h (differential hχ hx u))
    (differential hχ hx v)
  rw [coefficients_apply hχ hx,ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply] at hv
  rw [H.pt_time hz,hv,kc,fderivWithin_of_mem_nhds (H.c_inner hz)]
  change _ = -(2 * H.n z)⁻¹ * fderiv ℝ (a.spatialIn χ) (H.c χ z) (NormalFoliation.time E) _ _
  rw [he,H.lapse_c hx]
  have hn := (H.n_pos (openStrip_sub hz)).ne'
  field_simp
  rfl

theorem q_c : H.optical.q (H.pt z) = H.qc χ z := by
  have hβ := box_atlas (H.pt z).1 hχ
  have hp := H.pt_source hx
  have hy : H.c χ z ∈ (times 0 S : Set ℝ) ×ˢ χ.target := ⟨hz.1,χ.map_source hx⟩
  have hs : DifferentiableAt ℝ (a.lapseIn χ) (H.c χ z) :=
    ((a.lapse χ hχ).contDiffAt (((times 0 S).isOpen.prod χ.open_target).mem_nhds hy)
      ).differentiableAt (by simp)
  have hn : a.lapseIn χ (H.c χ z) ≠ 0 :=
    (H.lapse_c hx).trans_ne (H.n_pos (openStrip_sub hz)).ne'
  have he : Real.log ∘ a.lapseValue =ᶠ[𝓝 (H.pt z)]
      (fun y => Real.log (a.lapseIn χ y)) ∘ box (H.pt z).1 χ := by
    filter_upwards [(box (H.pt z).1 χ).open_source.mem_nhds hp] with r hr
    rw [box_source] at hr
    change _ = Real.log (a.n (r.1,χ.symm (χ r.2)))
    rw [χ.left_inv hr.2]
    rfl
  have h := act_coord hβ hp he ((H.pt_box hz χ).symm ▸ hs.log hn) H.optical.V
  have hV := box_deriv (H.pt z).1 hχ hp (H.optical.V (H.pt z))
  have h0 : (H.optical.V (H.pt z) : ℝ × E).1 = 0 := H.optical.phase.horizontal_N _
  rw [H.pt_box hz χ,fderiv.log hs hn,hV] at h
  refine h.trans ?_
  change (a.lapseIn χ (H.c χ z))⁻¹ * fderiv ℝ (a.lapseIn χ) (H.c χ z)
    ((H.optical.V (H.pt z) : ℝ × E).1,differential hχ hx (H.optical.V (H.pt z) : ℝ × E).2) = _
  rw [h0,H.V_coords hχ hz hx,H.lapse_c hx,qc,fderivWithin_of_mem_nhds (H.c_inner hz)]

omit hz hx in
/-- `TU` in a slice chart, at every interior point of the phase domain. -/
theorem TU_near {r : times 0 S × M} (hr : r.2 ∈ χ.source) (hΩ : includeInterior r ∈ H.Ω) :
    act a.T H.optical.U r = H.tu χ (r.1,χ r.2) := by
  have hp : r ∈ (box r.1 χ).source := by
    rw [box_source]
    exact ⟨mem_univ _,hr⟩
  have hy : ((r.1 : ℝ),χ r.2) ∈ Ioo 0 S ×ˢ χ.target := ⟨r.1.property,χ.map_source hr⟩
  have hd : DifferentiableAt ℝ (scalar χ H.U) (box r.1 χ r) := by
    refine (H.phase_inner hχ hy ?_).differentiableAt (by simp)
    change (r.1.val,χ.symm (χ r.2)) ∈ H.Ω
    rw [χ.left_inv hr]
    exact hΩ
  have he : H.optical.U =ᶠ[𝓝 r] scalar χ H.U ∘ box r.1 χ := by
    filter_upwards [(box r.1 χ).open_source.mem_nhds hp,H.optical.isOpen.mem_nhds hΩ]
      with w hw hw'
    rw [box_source] at hw
    rw [H.agrees _ hw']
    change _ = H.U (w.1.val,χ.symm (χ w.2))
    rw [χ.left_inv hw.2]
    rfl
  have hn : cylinder 0 S E ∈ 𝓝 ((r.1 : ℝ),χ r.2) :=
    prod_mem_nhds (Icc_mem_nhds r.1.property.1 r.1.property.2) univ_mem
  rw [act_coord (box_atlas r.1 hχ) hp he hd,a.T_coordinates r.1 hχ hp,NormalFoliation.normal,
    map_smul,smul_eq_mul,tu,fderivWithin_of_mem_nhds hn]
  rfl

theorem b_c : H.optical.b (H.pt z) = -(H.tu χ (H.c χ z))⁻¹ := by
  rw [H.optical.b_eq,H.TU_near hχ hx (H.pt_mem hz),H.pt_time hz]
  rfl

theorem tu_ne : H.tu χ (H.c χ z) ≠ 0 := by
  intro h
  have hb := H.optical.phase.positive_b (H.pt_mem hz)
  have := H.b_c hχ hz hx
  rw [h,inv_zero,neg_zero] at this
  exact hb.ne' this

theorem Tb_c : act a.T H.optical.b (H.pt z) =
    H.ttu χ (H.c χ z) * H.optical.b (H.pt z) ^ 2 := by
  have hp := H.pt_source hx
  have hc : DifferentiableAt ℝ (H.tu χ) (H.c χ z) :=
    (((H.tu_at hχ (openStrip_sub hz) hx).regular (H.c_mem (openStrip_sub hz))).contDiffAt
      (H.c_inner hz)).differentiableAt (by simp)
  have h0 := H.tu_ne hχ hz hx
  have hd : HasFDerivAt (fun y => -(H.tu χ y)⁻¹)
      (-(-(H.tu χ (H.c χ z) ^ 2)⁻¹ • fderiv ℝ (H.tu χ) (H.c χ z))) (H.c χ z) :=
    ((hasDerivAt_inv h0).comp_hasFDerivAt _ hc.hasFDerivAt).neg
  have he : H.optical.b =ᶠ[𝓝 (H.pt z)] (fun y => -(H.tu χ y)⁻¹) ∘ box (H.pt z).1 χ := by
    filter_upwards [(box (H.pt z).1 χ).open_source.mem_nhds hp,
      H.optical.isOpen.mem_nhds (H.pt_mem hz)] with w hw hw'
    rw [box_source] at hw
    rw [H.optical.b_eq,H.TU_near hχ hw.2 hw']
    rfl
  rw [act_coord (box_atlas (H.pt z).1 hχ) hp he ((H.pt_box hz χ).symm ▸ hd.differentiableAt),
    a.T_coordinates (H.pt z).1 hχ hp,H.pt_box hz χ,hd.fderiv,NormalFoliation.normal,map_smul,
    smul_eq_mul,H.b_c hχ hz hx,ttu,fderivWithin_of_mem_nhds (H.c_inner hz)]
  change _ * -(-(H.tu χ (H.c χ z) ^ 2)⁻¹ * fderiv ℝ (H.tu χ) (H.c χ z) (1,0)) = _
  rw [neg_sq,inv_pow]
  ring

/-- `Bb = 2Tb - Lb` with `Lb = -bd`. -/
theorem Bb_c : act H.optical.B H.optical.b (H.pt z) =
    2 * (H.ttu χ (H.c χ z) * H.optical.b (H.pt z) ^ 2) +
      H.optical.b (H.pt z) * H.optical.d (H.pt z) := by
  have h : act H.optical.B H.optical.b (H.pt z) =
      2 * act a.T H.optical.b (H.pt z) - act H.optical.L H.optical.b (H.pt z) := by
    change mvfderiv _ H.optical.b (H.pt z) (a.T (H.pt z) - H.optical.V (H.pt z)) =
      2 * mvfderiv _ H.optical.b (H.pt z) (a.T (H.pt z)) -
        mvfderiv _ H.optical.b (H.pt z) (a.T (H.pt z) + H.optical.V (H.pt z))
    rw [map_sub,map_add]
    ring
  rw [h,H.Tb_c hχ hz hx,H.optical.L_b (H.pt_mem hz)]
  ring

omit hz in
/-- The coordinate vectors of a section, on the closed cylinder. -/
theorem space_coords (hz : z ∈ strip S) (v : X) :
    differential hχ hx (spaceZ (E := E) H.x z v) = H.Zc χ z v := by
  have hd := ((H.chart χ hχ z hz hx).regular hz).differentiableWithinAt (by simp)
  let m := fun y => H.x (z.1,y)
  have he : HasFDerivAt (χ ∘ m) (H.Zc χ z) z.2 := ClosedData.slice_fderiv hz.1 hd
  have ht : Tendsto (fun y => (z.1,y)) (𝓝 z.2) (𝓝[strip S] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.prodMk continuous_id).continuousAt,
      Eventually.of_forall fun _ => ⟨hz.1,mem_univ _⟩⟩
  have hs : MDifferentiableAt 𝓘(ℝ,X) 𝓘(ℝ,E) m z.2 := by
    refine (((contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hx)).mdifferentiableAt
      (by simp)).comp z.2 he.differentiableAt.mdifferentiableAt).congr_of_eventuallyEq ?_
    filter_upwards [ht.eventually (H.near hz hx)] with y hy using (χ.left_inv hy).symm
  have hg := mfderiv_comp_apply z.2
    ((contMDiffAt_of_mem_maximalAtlas hχ hx).mdifferentiableAt (by simp)) hs v
  rw [mfderiv_eq_fderiv,he.fderiv] at hg
  exact hg.symm

omit hz in
/-- The induced metric in the chart, on the closed cylinder. -/
theorem metric_c (hz : z ∈ strip S) : sectionMetric a H.x z =
    (H.hc χ z).bilinearComp (H.Zc χ z) (H.Zc χ z) := by
  ext v w
  change a.h z.1 (H.x z) (spaceZ (E := E) H.x z v) (spaceZ (E := E) H.x z w) =
    coefficients χ (a.h z.1) (χ (H.x z)) (H.Zc χ z v) (H.Zc χ z w)
  rw [coefficients_apply hχ hx,← H.space_coords hχ hx hz,← H.space_coords hχ hx hz,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]

omit hχ hx in
/-- In the interior the spacetime vectors `Z_v` are the horizontal lifts of the slice vectors. -/
theorem Z_space (v : X) : (H.interior.Z z v : ℝ × E) = (0,spaceZ (E := E) H.x z v) := by
  have hχ := chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) (H.x z)
  have hx := mem_chart_source E (H.x z)
  have h := H.Z_coords hχ hz hx v
  exact Prod.ext h.1 ((differential hχ hx).injective
    (h.2.trans (H.space_coords hχ hx (openStrip_sub hz) v).symm))

omit hχ hx in
theorem gamma_inner : H.interior.γ z = sectionMetric a H.x z := by
  ext v w
  change a.metric (H.pt z) (H.interior.Z z v) (H.interior.Z z w) =
    a.h z.1 (H.x z) (spaceZ (E := E) H.x z v) (spaceZ (E := E) H.x z w)
  rw [a.metric_apply,H.Z_space hz v,H.Z_space hz w,H.pt_time hz]
  simp only [mul_zero,zero_add]
  rfl

end Curvature.Optical.FixedFace.Traces.Face
