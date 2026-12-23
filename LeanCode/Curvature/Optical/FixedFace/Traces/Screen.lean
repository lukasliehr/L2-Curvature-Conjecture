import Curvature.Optical.FixedFace.Traces.Relations
import Curvature.Optical.PlaneEnergy.Face

/-!
# Screen connection and area on an incoming face

Lemma `st:fd109-3:screen`. The screen projection of the spacetime derivative along the face is read
in the coordinate frame `Z_i`. It is torsion free along the sections and respects `γ_t`, so the
Koszul formula identifies it with the Levi-Civita derivative of `γ_t`. In the time direction it is
`∂_t + nχ^♯`. Both formulas are smooth up to the caps, which gives the plane energy cylinder of
duration `S` and the area and norm comparisons.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Optical.FixedFace.Traces.Face

open Sharp (X)
open RaySup (strip)
open ClosedData (times includeInterior)
open NormalFoliation (Data spaceL)
open Chart (Form christoffel koszul)
open AlongMap (velocity Regular RegularAt)
open scoped Curvature.NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {K S : ℝ}
    {a : Data (E := E) (times 0 S) M} (H : Face K S a) {z : ℝ × X}

/-! ### Symmetry of the screen forms -/

private theorem symm_strip (hS : 0 < S) {B : ℝ × X → Form X} (hB : ContDiffOn ℝ ∞ B (strip S))
    (h : ∀ z ∈ openStrip S, ∀ v w, B z v w = B z w v) (hz : z ∈ strip S) (v w : X) :
    B z v w = B z w v :=
  eqOn_strip hS ((hB.clm_apply contDiffOn_const).clm_apply contDiffOn_const).continuousOn
    ((hB.clm_apply contDiffOn_const).clm_apply contDiffOn_const).continuousOn
    (fun y hy => h y hy v w) hz

theorem chi_symm (hz : z ∈ strip S) (v w : X) :
    H.read₂ H.optical.chi z v w = H.read₂ H.optical.chi z w v :=
  symm_strip H.time.1 H.chi_smooth (fun y hy v w => by
    rw [H.chi_inner hy]
    exact H.optical.phase.chi_symm (H.pt_mem hy) ⟨_,H.interior.mem hy v⟩
      ⟨_,H.interior.mem hy w⟩) hz v w

theorem chiBar_symm (hz : z ∈ strip S) (v w : X) :
    H.read₂ H.optical.chiBar z v w = H.read₂ H.optical.chiBar z w v :=
  symm_strip H.time.1 H.chiBar_smooth (fun y hy v w => by
    rw [H.chiBar_inner hy]
    exact H.optical.chiBar_symm (H.pt_mem hy) ⟨_,H.interior.mem hy v⟩
      ⟨_,H.interior.mem hy w⟩) hz v w

theorem kP_symm (hz : z ∈ strip S) (v w : X) :
    H.read₂ H.optical.kP z v w = H.read₂ H.optical.kP z w v :=
  symm_strip H.time.1 H.kP_smooth (fun y hy v w => by
    rw [H.kP_inner hy,H.pull₂_apply,H.pull₂_apply]
    have e := H.optical.kP_apply (p := H.pt y)
    rw [e ⟨_,H.interior.mem hy v⟩ ⟨_,H.interior.mem hy w⟩,
      e ⟨_,H.interior.mem hy w⟩ ⟨_,H.interior.mem hy v⟩]
    exact Phase.spatial_second_symm a (H.pt y).1 (H.pt y).2 _ _) hz v w

/-! ### The plane energy cylinder -/

/-- The endomorphism `nχ^♯` of the projected connection along `∂_t`. -/
def drift (z : ℝ × X) : X →L[ℝ] X :=
  (H.γ z).inverse.comp (H.n z • H.read₂ H.optical.chi z)

theorem drift_pair (hz : z ∈ strip S) (v w : X) :
    H.γ z (H.drift z v) w = H.n z * H.read₂ H.optical.chi z v w :=
  DFunLike.congr_fun ((H.gamma_invertible hz).self_apply_inverse
    ((H.n z • H.read₂ H.optical.chi z) v)) w

theorem drift_smooth : ContDiffOn ℝ ∞ H.drift (strip S) :=
  H.inverse_smooth.clm_comp (H.n_smooth.smul H.chi_smooth)

theorem gamma_time (hz : z ∈ strip S) (v w : X) :
    dtime S H.γ z v w = 2 * (H.n z * H.read₂ H.optical.chi z v w) := by
  have hn := (H.n_pos hz).ne'
  rw [H.chi_read hz]
  change _ = 2 * (H.n z * ((2 * H.n z)⁻¹ * dtime S H.γ z v w))
  field_simp

/-- The section metrics over all times, constant outside `[0,S]`. -/
def sections (r : ℝ) : Heat.Plane.Comparable K where
  one_le := H.bound
  g y := H.γ ((projIcc 0 S H.time.1.le r).val,y)
  smooth := by
    have h := H.gamma_smooth.comp (s := univ)
      (contDiff_const (c := (projIcc 0 S H.time.1.le r).val) |>.prodMk contDiff_id).contDiffOn
      fun y _ => ⟨(projIcc 0 S H.time.1.le r).property,mem_univ _⟩
    exact contDiffOn_univ.mp h
  symm y := H.gamma_symm (z := ((projIcc 0 S H.time.1.le r).val,y))
    ⟨(projIcc 0 S H.time.1.le r).property,mem_univ _⟩
  bounds y := H.metric ((projIcc 0 S H.time.1.le r).val,y)
    ⟨(projIcc 0 S H.time.1.le r).property,mem_univ _⟩

theorem sections_eq {r : ℝ} (hr : r ∈ Icc 0 S) (y : X) : (H.sections r).g y = H.γ (r,y) := by
  change H.γ ((projIcc 0 S H.time.1.le r).val,y) = _
  rw [projIcc_of_mem H.time.1.le hr]

/-- The cylinder of `st:fm109-3:plane-energy` given by the face, with `s = S`. -/
def plane : PlaneEnergy K S where
  time := H.time
  P := H.sections
  metric := H.gamma_smooth.congr fun z hz => H.sections_eq hz.1 z.2
  n := H.n
  smooth := H.n_smooth
  lapse := H.lapse
  A := H.drift
  connection := H.drift_smooth
  compatible t ht x v w := by
    have hz : ((t,x) : ℝ × X) ∈ strip S := ⟨ht,mem_univ _⟩
    have h := ((ray_time H.gamma_smooth hz).clm_apply (hasDerivWithinAt_const _ _ v)).clm_apply
      (hasDerivWithinAt_const _ _ w)
    refine ((h.congr_deriv (by simp : _ = dtime S H.γ (t,x) v w)).congr (fun r hr => by
      rw [H.sections_eq hr]) (by rw [H.sections_eq ht])).congr_deriv ?_
    rw [H.gamma_time hz,H.sections_eq ht,H.drift_pair hz,H.gamma_symm hz v,H.drift_pair hz,
      H.chi_symm hz w v]
    ring

/-! ### The projected spacetime derivative -/

/-- The coordinates of the screen projection of a spacetime vector in the frame `Z_i`. -/
def tan (z : ℝ × X) (x : TangentSpace 𝓘(ℝ,ℝ × E) (H.pt z)) : X :=
  (H.γ z).inverse ((a.metric (H.pt z) x).comp (H.interior.Z z))

theorem tan_pair (hz : z ∈ strip S) (x : TangentSpace 𝓘(ℝ,ℝ × E) (H.pt z)) (w : X) :
    H.γ z (H.tan z x) w = a.metric (H.pt z) x (H.interior.Z z w) :=
  DFunLike.congr_fun ((H.gamma_invertible hz).self_apply_inverse
    ((a.metric (H.pt z) x).comp (H.interior.Z z))) w

/-- `Z(tan x) = Πx`: the coordinates describe the screen projection. -/
theorem Z_tan (hz : z ∈ openStrip S) (x : TangentSpace 𝓘(ℝ,ℝ × E) (H.pt z)) :
    H.interior.Z z (H.tan z x) = (H.optical.screen.fibre (H.pt z)).proj x := by
  have hv := H.optical.screen.validAt (H.pt_mem hz)
  obtain ⟨w,hw⟩ := H.Z_surj hz (hv.proj_mem x)
  have h : H.tan z x = w := by
    refine (H.gamma_invertible (openStrip_sub hz)).injective (ContinuousLinearMap.ext fun v => ?_)
    rw [H.tan_pair (openStrip_sub hz),γ,← H.gamma_inner hz]
    change _ = a.metric (H.pt z) (H.interior.Z z w) (H.interior.Z z v)
    rw [hw]
    exact ((H.optical.screen.fibre (H.pt z)).proj_pair x ⟨_,H.interior.mem hz v⟩).symm
  rw [h,hw]

private theorem inner_c1 : ContMDiffOn 𝓘(ℝ,ℝ × X) 𝓘(ℝ,ℝ × E) 1 H.pt (openStrip S) :=
  H.interior.smooth.of_le (by simp)

variable {O : Set (ℝ × X)} {W : ℝ × X → X}

/-- A `C¹` section field is regular along the face in every direction. -/
theorem regular_field (hO : IsOpen O) (hs : O ⊆ openStrip S) (hW : ContDiffOn ℝ 1 W O)
    (V : ℝ × X) : Regular O V (fun y => H.interior.Z y (W y)) := by
  intro χ hχ y hy hx
  have hf : ContDiffAt ℝ ∞ (χ ∘ H.pt) y := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_of_mem_maximalAtlas hχ hx).comp y
      (H.interior.smooth.contMDiffAt (openStrip_open.mem_nhds (hs hy))))
  have hc : ContDiffAt ℝ 1 (fun w => fderiv ℝ (χ ∘ H.pt) w (0,W w)) y :=
    ((hf.fderiv_right (m := ∞) (by simp)).of_le (by simp)).clm_apply
      (contDiffAt_const.prodMk (hW.contDiffAt (hO.mem_nhds hy)))
  refine (AlongMap.of_contDiffAt V hc).congr ?_
  have hm := (H.interior.smooth.contMDiffAt (openStrip_open.mem_nhds (hs hy))).continuousAt
  filter_upwards [hO.mem_nhds hy,hm.preimage_mem_nhds (χ.open_source.mem_nhds hx)] with w hw hw'
  have hh := H.inner_c1.contMDiffAt (openStrip_open.mem_nhds (hs hw))
  refine (AlongMap.coords_velocity (H := H.pt) hχ hw' hh (0,W w)).trans ?_
  exact ((AlongMap.chart_c1 (H := H.pt) hχ hw' hh).differentiableAt (by simp)).lineDeriv_eq_fderiv

/-- The coordinates of `Π∇_V Z_w` for a constant label vector `w`. -/
def coeff (z V : ℝ × X) (w : X) : X :=
  H.tan z (AlongMap.D a.smooth V (fun y => H.interior.Z y w) z)

private theorem line_eq (hz : z ∈ openStrip S) (V : ℝ × X) {W' : ℝ × X → X}
    (hW : DifferentiableAt ℝ W z) (hW' : DifferentiableAt ℝ W' z) :
    HasLineDerivAt ℝ (fun y => a.metric (H.pt y) (H.interior.Z y (W y)) (H.interior.Z y (W' y)))
      (fderiv ℝ H.γ z V (W z) (W' z) + H.γ z (fderiv ℝ W z V) (W' z) +
        H.γ z (W z) (fderiv ℝ W' z V)) z V := by
  have hd : HasFDerivAt H.γ (fderiv ℝ H.γ z) z :=
    (((H.gamma_smooth z (openStrip_sub hz)).contDiffAt (strip_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
  have h := ((hd.clm_apply hW.hasFDerivAt).clm_apply hW'.hasFDerivAt).hasLineDerivAt V
  have he : (fun y => a.metric (H.pt y) (H.interior.Z y (W y)) (H.interior.Z y (W' y))) =ᶠ[𝓝 z]
      fun y => H.γ y (W y) (W' y) := by
    filter_upwards [openStrip_open.mem_nhds hz] with y hy
    rw [γ,← H.gamma_inner hy]
    rfl
  refine (h.congr_of_eventuallyEq he).congr_deriv ?_
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  ring

/-- The projected derivative respects the section metric in every direction. -/
theorem metric_rule (hz : z ∈ openStrip S) (V : ℝ × X) (v w : X) :
    fderiv ℝ H.γ z V v w = H.γ z (H.coeff z V v) w + H.γ z v (H.coeff z V w) := by
  have hr (v : X) := H.regular_field openStrip_open Subset.rfl
    (contDiffOn_const (c := v)) V
  have h := AlongMap.metric_pairing a.smooth openStrip_open H.inner_c1 (hr v) (hr w) hz
  have h' := H.line_eq hz V (W := fun _ => v) (W' := fun _ => w) (differentiableAt_const _)
    (differentiableAt_const _)
  have e := h'.unique h
  rw [fderiv_const_apply,fderiv_const_apply,zero_apply,map_zero,map_zero,zero_apply,add_zero,
    add_zero] at e
  rw [e,H.gamma_symm (openStrip_sub hz) v,coeff,coeff,H.tan_pair (openStrip_sub hz),
    H.tan_pair (openStrip_sub hz),a.metric_symm (H.pt z) (H.interior.Z z v)]
  rfl

/-- The product rule for the projected derivative of a section field. -/
theorem coeff_field (hO : IsOpen O) (hs : O ⊆ openStrip S) (hW : ContDiffOn ℝ 1 W O)
    (hz : z ∈ O) (V : ℝ × X) :
    H.tan z (AlongMap.D a.smooth V (fun y => H.interior.Z y (W y)) z) =
      fderiv ℝ W z V + H.coeff z V (W z) := by
  have hz' := hs hz
  have hc := openStrip_sub hz'
  refine (H.gamma_invertible hc).injective (ContinuousLinearMap.ext fun w => ?_)
  have h := AlongMap.metric_pairing a.smooth hO (H.inner_c1.mono hs)
    (H.regular_field hO hs hW V) (H.regular_field hO hs (contDiffOn_const (c := w)) V) hz
  have h' := H.line_eq hz' V (W' := fun _ => w)
    ((hW.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)) (differentiableAt_const _)
  have e := h'.unique h
  rw [fderiv_const_apply,zero_apply,map_zero,add_zero,H.metric_rule hz' V,
    ← H.tan_pair hc] at e
  have e₂ : a.metric (H.pt z) (H.interior.Z z (W z))
      (AlongMap.D a.smooth V (fun y => H.interior.Z y w) z) =
      H.γ z (W z) (H.coeff z V w) := by
    rw [a.metric_symm,H.gamma_symm hc,coeff,H.tan_pair hc]
  have e₃ : H.γ z (H.coeff z V (W z)) w + H.γ z (W z) (H.coeff z V w) +
      H.γ z (fderiv ℝ W z V) w =
      H.γ z (H.tan z (AlongMap.D a.smooth V (fun y => H.interior.Z y (W y)) z)) w +
        H.γ z (W z) (H.coeff z V w) := e.trans (congrArg (_ + ·) e₂)
  rw [map_add,add_apply]
  linarith

/-- Along the sections the projected derivative has no torsion. -/
theorem coeff_symm (hz : z ∈ openStrip S) (v w : X) :
    H.coeff z (0,v) w = H.coeff z (0,w) v :=
  congrArg (H.tan z) (AlongMap.torsion a.smooth openStrip_open H.inner_c1
    (H.interior.mixed (0,v) (0,w)) hz)

/-- The slice of the section metric at time `t` as a plane metric. -/
theorem leaf_chart (hz : z ∈ strip S) : Chart.IsMetricOn (fun y => H.γ (z.1,y)) univ := by
  have h := (H.sections z.1).chart
  rwa [show (H.sections z.1).g = fun y => H.γ (z.1,y) from funext (H.sections_eq hz.1)] at h

theorem leaf_deriv (hz : z ∈ strip S) : fderiv ℝ (fun y => H.γ (z.1,y)) z.2 =
    (fderivWithin ℝ H.γ (strip S) z).comp (spaceL X) :=
  (ClosedData.slice_fderiv hz.1 ((H.gamma_smooth z hz).differentiableWithinAt (by simp))).fderiv

/-- Along the sections the projected derivative is the Levi-Civita derivative of `γ_t`. -/
theorem coeff_sect (hz : z ∈ openStrip S) (v w : X) :
    H.coeff z (0,v) w = christoffel (fun y => H.γ (z.1,y)) z.2 v w := by
  have hc := openStrip_sub hz
  refine (H.gamma_invertible hc).injective (ContinuousLinearMap.ext fun u => ?_)
  have h := (H.leaf_chart hc).christoffel_lower (mem_univ z.2) v w u
  have e (u v w : X) : fderiv ℝ (fun y => H.γ (z.1,y)) z.2 u v w =
      H.γ z (H.coeff z (0,u) v) w + H.γ z v (H.coeff z (0,u) w) := by
    rw [H.leaf_deriv hc,fderivWithin_of_mem_nhds (strip_nhds hz)]
    exact H.metric_rule hz (0,u) v w
  rw [e,e,e,H.coeff_symm hz w v,H.coeff_symm hz u v,H.coeff_symm hz u w,
    H.gamma_symm hc w,H.gamma_symm hc v (H.coeff z (0,w) u)] at h
  refine Eq.trans ?_ h.symm
  ring

/-- In the time direction the projected derivative has the coefficient `nχ^♯`. -/
theorem coeff_time (hz : z ∈ openStrip S) (w : X) : H.coeff z (1,0) w = H.drift z w := by
  have hc := openStrip_sub hz
  refine (H.gamma_invertible hc).injective (ContinuousLinearMap.ext fun u => ?_)
  rw [coeff,H.tan_pair hc,H.drift_pair hc,H.chi_inner hz,H.pull₂_apply]
  have hl : a.lapseValue (H.pt z) = H.n z := H.lapse_pt hz
  exact (H.interior.derivativeZ_pair hz w u).trans ((H.interior.K_eq hz w u).trans
    (congrArg (· * _) hl))

end Curvature.Optical.FixedFace.Traces.Face
