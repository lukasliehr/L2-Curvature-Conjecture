import Curvature.Dispersive.Phase.Regularity
import Curvature.Optical.AngularGeometry.Local
import Curvature.Optical.NormalizedPhase.Frame

/-!
# A normalized phase in a chart of the angles

The connection of Definition `st:fd119-1:phase` with the calculus of
`Optical.AngularGeometry`. In the chart at a fixed angle, `-U` is an optical family on the
whole slab. Its first order data at `(p,ξθ)` are the coefficients of the definition at `(p,θ)`,
and the coordinate derivative in the velocity of v is the angular derivative on `T_θS²`.
Every point of the product is allowed, the points of both time faces included.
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
open Dispersive (angularD angularD_of_line line line_zero line_continuous velocity velocity_deriv)
open Chart (Form Lin)

variable {τ m : ℝ} {I : Set ℝ}

namespace Product

variable (P : Product τ m I) (U : Family) (p : Event) (θ : Sphere)

/-- The slab with the chart of the angles at θ. -/
def patch : Patch Event ChartPlane where
  S := P.slab
  U := univ
  Ξ := (extChartAt (𝓡 2) θ).target
  unique := P.unique
  dense := P.dense
  openU := isOpen_univ
  openΞ := isOpen_extChartAt_target θ

theorem mem_patch {q : Event × ChartPlane} :
    q ∈ (P.patch θ).R ↔ q.1 ∈ P.slab ∧ q.2 ∈ (extChartAt (𝓡 2) θ).target := by
  simp [patch,Patch.R,Patch.K]

def localMetric : LocalMetric Event ChartPlane where
  toPatch := P.patch θ
  g := P.metric
  smooth_g := P.smooth_metric.mono inter_subset_left
  symm := fun _ hz => P.metric_symm hz.1
  invertible := fun _ hz => P.metric_invertible hz.1

theorem cov_eq (Y : Event × ChartPlane → Event) (q : Event × ChartPlane) :
    (P.localMetric θ).cov Y q = P.cov (fun z => Y (z,q.2)) q.1 := rfl

/-- The first order data of the phase at a point and an angle. -/
def jet : Jet Event where
  g := P.metric p
  T := P.T p
  N := (0,P.V U p θ)
  DT := P.cov P.T p
  DL := P.cov (fun q => P.L U q θ) p
  dn := fderivWithin ℝ (fun q => Real.log (P.n q)) P.slab p
  db := fderivWithin ℝ (fun q => Real.log (P.b U q θ)) P.slab p

theorem jet_L : (P.jet U p θ).L = P.L U p θ := rfl

theorem jet_B : (P.jet U p θ).B = P.B U p θ := rfl

theorem jet_k (X Y : Space) : (P.jet U p θ).k (0,X) (0,Y) = P.k p X Y := rfl

variable {p} (hp : p ∈ P.slab)
include hp

theorem jet_proj (X : Event) : (P.jet U p θ).proj X = (0,P.proj U p θ X.2) := by
  have hn := (P.n_pos hp).ne'
  have ht : P.metric p X (P.T p) = -(P.n p * X.1) := by rw [P.metric_symm hp,P.T_pair hp]
  have hv : P.metric p X (0,P.V U p θ) = P.h p (P.V U p θ) X.2 := by
    rw [P.metric_apply,P.h_symm hp X.2]
    simp
  rw [Jet.proj_apply]
  change X + P.metric p X (P.T p) • P.T p - P.metric p X (0,P.V U p θ) • (0,P.V U p θ) = _
  rw [ht,hv,proj_apply]
  ext1
  · simp only [T,Prod.fst_sub,Prod.fst_add,Prod.smul_fst,smul_eq_mul,mul_zero,sub_zero]
    field_simp
    ring
  · simp [T]

/-- The slice gradient of a smooth function is dual to its differential on slice vectors. -/
theorem slope_apply {f : Event → ℝ} (hf : DifferentiableWithinAt ℝ f P.slab p) (v : Space) :
    P.h p (P.slope f p) v = fderivWithin ℝ f P.slab p (0,v) := by
  rw [P.slope_pair hp,(P.slice_deriv hf hp).fderiv]
  rfl

theorem a_apply (v : Space) :
    P.h p (P.a p) v = fderivWithin ℝ (fun q => Real.log (P.n q)) P.slab p (0,v) :=
  P.slope_apply hp ((P.smooth_n_on.log fun _ h => (P.n_pos h).ne').differentiableOn
    (by simp) p hp) v

theorem jet_d : (P.jet U p θ).d = P.d U p θ := by
  rw [Product.d,P.a_apply hp]
  rfl

theorem jet_kappa (X : Event) : (P.jet U p θ).kappa X = P.kappa U p θ X.2 := by
  rw [Jet.kappa_apply,P.jet_proj U θ hp]
  exact P.jet_k U p θ _ _

theorem jet_U (X : Event) : (P.jet U p θ).U X = P.kappaBar U p θ X.2 := by
  rw [Jet.U_apply,P.jet_kappa U θ hp,Jet.v_apply,P.jet_proj U θ hp,kappaBar_apply,P.a_apply hp]
  rfl

theorem jet_zeta (X : Event) : (P.jet U p θ).zeta X = P.zeta U p θ X.2 := by
  rw [Jet.zeta_apply,P.jet_kappa U θ hp,P.jet_proj U θ hp,zeta_apply,dlogb_apply]
  rfl

theorem jet_chi (X Y : Event) : (P.jet U p θ).chi X Y = P.chi U p θ X.2 Y.2 := by
  rw [Jet.chi_apply,P.jet_proj U θ hp,P.jet_proj U θ hp,chi_apply]
  rfl

omit hp

section Angle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Event → Sphere → F}
    (hp : p ∈ P.slab)
    (hf : (P.patch θ).Smooth fun q => f q.1 ((extChartAt (𝓡 2) θ).symm q.2))
include hp hf

theorem chart_differentiable : DifferentiableAt ℝ (fun y => f p ((extChartAt (𝓡 2) θ).symm y))
    (extChartAt (𝓡 2) θ θ) :=
  (hf.angle (q := (p,extChartAt (𝓡 2) θ θ))
    ((P.mem_patch θ).mpr ⟨hp,mem_extChartAt_target θ⟩)).differentiableAt

omit hp hf [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem chart_eventually (f : Event → Sphere → F) (p : Event) : f p =ᶠ[𝓝 θ]
    (fun y => f p ((extChartAt (𝓡 2) θ).symm y)) ∘ extChartAt (𝓡 2) θ :=
  Filter.mem_of_superset ((isOpen_extChartAt_source (I := 𝓡 2) θ).mem_nhds
    (mem_extChartAt_source θ)) fun _ hν => congrArg (f p) ((extChartAt (𝓡 2) θ).left_inv hν).symm

theorem angle_differentiable : MDifferentiableAt (𝓡 2) 𝓘(ℝ,F) (f p) θ := by
  have hx : MDifferentiableAt (𝓡 2) 𝓘(ℝ,ChartPlane) (extChartAt (𝓡 2) θ) θ :=
    (contMDiffAt_extChartAt (n := ∞)).mdifferentiableAt (by simp)
  exact ((P.chart_differentiable θ hp hf).mdifferentiableAt.comp θ hx).congr_of_eventuallyEq
    (chart_eventually θ f p)

/-- The angular derivative computed in the chart. -/
theorem dot_velocity (v : planeAt θ) :
    dot (velocity θ v) (fun q => f q.1 ((extChartAt (𝓡 2) θ).symm q.2)) (p,extChartAt (𝓡 2) θ θ) =
      angularD (f p) θ v := by
  have hd := P.chart_differentiable θ hp hf
  symm
  refine angularD_of_line (P.angle_differentiable θ hp hf) ?_
  have hl := line_continuous θ v
  rw [ContinuousAt,line_zero] at hl
  have hh : HasFDerivAt (fun y => f p ((extChartAt (𝓡 2) θ).symm y))
      (fderiv ℝ (fun y => f p ((extChartAt (𝓡 2) θ).symm y)) (extChartAt (𝓡 2) θ θ))
      (extChartAt (𝓡 2) θ (line θ v 0)) := by
    rw [line_zero]
    exact hd.hasFDerivAt
  have hk := hh.comp_hasDerivAt (0:ℝ) (velocity_deriv θ v)
  exact hk.congr_of_eventuallyEq (hl.eventually (chart_eventually θ f p))

end Angle

end Product

namespace Phase

variable {P : Product τ m I} {U : Family} (h : Phase P U) {p : Event} (hp : p ∈ P.slab) (θ : Sphere)
include h

theorem smooth_chart :
    (P.patch θ).Smooth fun q => U (q.1.1,q.1.2,(extChartAt (𝓡 2) θ).symm q.2) := by
  intro q hq
  obtain ⟨⟨ht,_⟩,hy⟩ := (P.mem_patch θ).mp hq
  let e := chartAt ChartPlane θ
  have hy' : q.2 ∈ e.target := by simpa [e] using hy
  have hg := Slab.product_iff.mp h.smooth (chartAt Space q.1.2) (chart_mem_maximalAtlas _) e
    (chart_mem_maximalAtlas θ) q.1.1 ht q.1.2 (mem_chart_source _ _) (e.symm q.2)
    (e.map_target hy')
  rw [e.right_inv hy'] at hg
  have hr := hg.regular ⟨ht,mem_univ _⟩
  have hc : ContDiff ℝ ∞ (fun z : Event × ChartPlane => (z.1.1,z.1.2,z.2)) := by fun_prop
  exact hr.comp (f := fun z : Event × ChartPlane => (z.1.1,z.1.2,z.2)) q
    hc.contDiffAt.contDiffWithinAt fun z hz => ⟨((P.mem_patch θ).mp hz).1.1,mem_univ _⟩

/-- The optical family `-U` in the chart of the angles at θ. -/
def optics : LocalOptics Event ChartPlane where
  toLocalMetric := P.localMetric θ
  n := P.n
  τ := ContinuousLinearMap.fst ℝ ℝ Space
  T := P.T
  u := fun q => -U (q.1.1,q.1.2,(extChartAt (𝓡 2) θ).symm q.2)
  smooth_n := P.smooth_n_on.mono inter_subset_left
  smooth_T := P.smooth_T.mono inter_subset_left
  smooth_u := (h.smooth_chart θ).neg
  positive := fun _ hz => P.n_pos hz.1
  unit := fun _ hz => P.T_unit hz.1
  lower := fun _ hz X => P.T_pair hz.1 X
  rising := fun q hq => by
    have hp := ((P.mem_patch θ).mp hq).1
    change 0 < fderivWithin ℝ (fun z : Event => -U (z.1,z.2,_)) P.slab q.1 (P.T q.1)
    rw [fderivWithin_fun_neg (P.unique _ hp),neg_apply]
    have ht := h.negative _ hp ((extChartAt (𝓡 2) θ).symm q.2)
    rw [h.TU_eq hp] at ht
    exact neg_pos.mpr ht
  null := fun q hq => by
    have hp := ((P.mem_patch θ).mp hq).1
    let ν := (extChartAt (𝓡 2) θ).symm q.2
    have hb := (h.b_pos hp ν).ne'
    have hd : (P.patch θ).D (fun q => -U (q.1.1,q.1.2,(extChartAt (𝓡 2) θ).symm q.2)) q =
        -(P.b U q.1 ν)⁻¹ • P.metric q.1 (P.L U q.1 ν) := by
      refine ContinuousLinearMap.ext fun X => ?_
      change fderivWithin ℝ (fun z : Event => -U (z.1,z.2,ν)) P.slab q.1 X = _
      rw [fderivWithin_fun_neg (P.unique _ hp),smul_apply,h.L_pair hp,neg_apply,smul_eq_mul]
      change -P.dU U q.1 ν X = _
      field_simp
    change (P.patch θ).D _ q ((P.metric q.1).inverse ((P.patch θ).D _ q)) = 0
    rw [hd,map_smul,(P.metric_invertible hp).inverse_apply_self,map_smul,smul_apply,h.L_null hp,
      smul_zero,smul_zero]

end Phase

end Curvature.Optical.NormalizedPhase
