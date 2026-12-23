import Curvature.Dispersive.Phase.Angular
import Curvature.Geometry.AtlasConnection
import Curvature.Geometry.Current.Tangent
import Curvature.Geometry.MetricDefinitions.Core
import Curvature.Geometry.RegularSections
import Curvature.Measure.Coarea.ConnectionIdentities.Gradient
import Curvature.Measure.Coarea.NullSetting.Optical

/-!
# The angular normal identity on a single slice

Lemma `st:xp-s115:slice-tangent`. The normal `N = -b∇φ_ω` of a smooth family of phases on a
Riemannian slice is computed in a product chart, so it is jointly smooth in the point and the
angle. Metricity and the symmetry of the Hessian give `∇N`. The Christoffel symbols do not depend
on the angle, and the angular derivative of this identity gives `∇_X d_ωN[v]`.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.PhaseSlab.SliceTangent

open Angular (Sphere planeAt)
open Atlas (coefficients differential coefficients_apply vectorCoords vectorCoords_apply
  vectorCoords_action vectorCoords_regularAt_iff)
open Chart (Form christoffel)
open Dispersive (angularD line line_zero line_smooth line_continuous line_deriv mixed_param)

section Coordinates

variable {E Q F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative in the first variable of a smooth function is smooth in both variables. -/
theorem partial_smooth {f : E × Q → F} {z : E × Q} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun w : E × Q => fderiv ℝ (fun x => f (x,w.2)) w.1) z := by
  have hd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f w :=
    ((hf.of_le (m := 1) (by simp)).eventually (by simp)).mono fun w hw =>
      hw.differentiableAt (by simp)
  have he : (fun w : E × Q => fderiv ℝ (fun x => f (x,w.2)) w.1) =ᶠ[𝓝 z]
      fun w => (fderiv ℝ f w).comp (.inl ℝ E Q) := hd.mono fun w hw =>
    (HasFDerivAt.comp (g := f) (f := fun x => (x,w.2)) w.1 hw.hasFDerivAt
      (hasFDerivAt_prodMk_left w.1 w.2)).fderiv
  exact ((hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const).congr_of_eventuallyEq he

variable (G : E → Form E) (f : E × Q → ℝ)

/-- The gradient of a phase with a parameter, in coordinates. -/
def gradC (z : E × Q) : E := (G z.1).inverse (fderiv ℝ (fun x => f (x,z.2)) z.1)

/-- The inverse length of the gradient, in coordinates. -/
def lapseC (z : E × Q) : ℝ := (√(G z.1 (gradC G f z) (gradC G f z)))⁻¹

/-- The normal in coordinates. -/
def normalC (z : E × Q) : E := -(lapseC G f z • gradC G f z)

variable {G f} [CompleteSpace E] {S : Set E} {z : E × Q}

theorem gradC_smooth (hG : Chart.IsMetricOn G S) (hz : z.1 ∈ S) (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (gradC G f) z :=
  ((hG.smooth_inverse.contDiffAt (hG.isOpen.mem_nhds hz)).comp z contDiffAt_fst).clm_apply
    (partial_smooth hf)

theorem lapseC_smooth (hG : Chart.IsMetricOn G S) (hz : z.1 ∈ S) (hf : ContDiffAt ℝ ∞ f z)
    (h₀ : 0 < G z.1 (gradC G f z) (gradC G f z)) : ContDiffAt ℝ ∞ (lapseC G f) z := by
  have hg := gradC_smooth hG hz hf
  exact ((((hG.smooth.contDiffAt (hG.isOpen.mem_nhds hz)).comp z contDiffAt_fst).clm_apply
    hg).clm_apply hg |>.sqrt h₀.ne').inv (Real.sqrt_pos.mpr h₀).ne'

theorem normalC_smooth (hG : Chart.IsMetricOn G S) (hz : z.1 ∈ S) (hf : ContDiffAt ℝ ∞ f z)
    (h₀ : 0 < G z.1 (gradC G f z) (gradC G f z)) : ContDiffAt ℝ ∞ (normalC G f) z :=
  ((lapseC_smooth hG hz hf h₀).smul (gradC_smooth hG hz hf)).neg

end Coordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

local notation "𝓢" => 𝓘(ℝ,E)
local notation "Plane₂" => EuclideanSpace ℝ (Fin 2)

/-- A Riemannian metric g, a symmetric tensor k and a smooth family of phases on `Σ × S²` without
critical points. No regularity of k is needed. -/
structure Data (g k : BilinearField 𝓘(ℝ,E) M) (φ : M × Sphere → ℝ) : Prop where
  metric : IsRiemannian 𝓘(ℝ,E) g
  symm : ∀ p u v, k p u v = k p v u
  phase : ContMDiff (𝓘(ℝ,E).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ φ
  regular : ∀ p θ, mvfderiv 𝓘(ℝ,E) (fun q => φ (q,θ)) p ≠ 0

/-- A bilinear field with values in the forms on the model space. -/
def form (g : BilinearField 𝓘(ℝ,E) M) (p : M) : Form E := g p

/-- The vector `a^♯` of a covector. -/
def sharp (g : BilinearField 𝓘(ℝ,E) M) (p : M) (a : E →L[ℝ] ℝ) : E := (form g p).inverse a

namespace Data

variable {g k : BilinearField 𝓘(ℝ,E) M} {φ : M × Sphere → ℝ} (H : Data g k φ) (p : M) (θ : Sphere)

/-- The slice gradient `∇φ_ω`. -/
def slope (_ : Data g k φ) (p : M) (θ : Sphere) : E := gradient 𝓢 g (fun q => φ (q,θ)) p

/-- `b = |∇φ_ω|⁻¹`. -/
def b : ℝ := (√(form g p (H.slope p θ) (H.slope p θ)))⁻¹

/-- `N = -b∇φ_ω`. -/
def N : E := -(H.b p θ • H.slope p θ)

/-- `Π = I - N ⊗ N^♭`. -/
def proj : E →L[ℝ] E := .id ℝ E - (form g p (H.N p θ)).smulRight (H.N p θ)

include H in
theorem form_symm (u v : E) : form g p u v = form g p v u := H.metric.symm p u v

include H in
theorem form_pos {v : E} (hv : v ≠ 0) : 0 < form g p v v := H.metric.positive p v hv

theorem proj_apply (v : E) :
    H.proj p θ v = v - form g p (H.N p θ) v • H.N p θ := rfl

theorem proj_eq {v : E} (hv : form g p v (H.N p θ) = 0) : H.proj p θ v = v := by
  rw [proj_apply,H.form_symm,hv,zero_smul,sub_zero]

theorem proj_pair (u v : E) :
    form g p (H.proj p θ u) v = form g p u (H.proj p θ v) := by
  rw [proj_apply,proj_apply,map_sub,map_sub,map_smul,map_smul,sub_apply,
    smul_apply,smul_eq_mul,smul_eq_mul,H.form_symm p u (H.N p θ)]
  ring

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The covariant derivative of a vector field of the slice. -/
def nabla (Y : M → E) (p : M) : E →L[ℝ] E := H.metric.toSmoothMetric.vectorDerivative Y p

/-- `θ(X,Y) = g(∇_X N,Y)`. -/
def theta : Form E := (form g p).comp (H.nabla (fun q => H.N q θ) p)

/-- `χ = θ - k` on `N^⊥`, extended by Π in both slots. -/
def chi : Form E := (H.theta p θ - form k p).bilinearComp (H.proj p θ) (H.proj p θ)

/-- χ with the second slot raised. -/
def chiEnd : E →L[ℝ] E := (form g p).inverse.comp (H.chi p θ)

/-- `κ = k(N,·)` on `N^⊥`, extended by Π. -/
def kappa : E →L[ℝ] ℝ := (form k p (H.N p θ)).comp (H.proj p θ)

/-- The slice differential of `log b`. -/
def dlog : E →L[ℝ] ℝ := mvfderiv 𝓢 (fun q => Real.log (H.b q θ)) p

/-- `ζ_Σ = κ + d(log b)` on `N^⊥`, extended by Π. -/
def zeta : E →L[ℝ] ℝ := H.kappa p θ + (H.dlog p θ).comp (H.proj p θ)

/-- `W = d_ωN[v]` at a fixed point. -/
def W : planeAt θ →L[ℝ] E := angularD (fun ν => H.N p ν) θ

/-- `U = Π(d_ωχ[v])Π`, with the angular derivative at a fixed point. -/
def U (v : planeAt θ) : E →L[ℝ] E :=
  (H.proj p θ).comp ((angularD (fun ν => H.chiEnd p ν) θ v).comp (H.proj p θ))

/-! ### Pointwise algebra -/

include H in
theorem form_inverse (a : E →L[ℝ] ℝ) : form g p (sharp g p a) = a :=
  (H.metric.toSmoothMetric.invertible p).self_apply_inverse a

theorem slope_pair (v : E) :
    form g p (H.slope p θ) v = mvfderiv 𝓢 (fun q => φ (q,θ)) p v :=
  H.metric.toSmoothMetric.gradient_pairing _ p v

theorem slope_pos : 0 < form g p (H.slope p θ) (H.slope p θ) := by
  refine H.form_pos p fun h => H.regular p θ (ContinuousLinearMap.ext fun v => ?_)
  rw [← H.slope_pair p θ v,h,map_zero]
  rfl

theorem b_pos : 0 < H.b p θ := inv_pos.mpr (Real.sqrt_pos.mpr (H.slope_pos p θ))

theorem slope_eq : H.slope p θ = -((H.b p θ)⁻¹ • H.N p θ) := by
  rw [N,smul_neg,neg_neg,smul_smul,inv_mul_cancel₀ (H.b_pos p θ).ne',one_smul]

/-- `g(N,N) = 1`. -/
theorem unit : form g p (H.N p θ) (H.N p θ) = 1 := by
  have h := Real.mul_self_sqrt (H.slope_pos p θ).le
  have hn := (Real.sqrt_pos.mpr (H.slope_pos p θ)).ne'
  rw [N,map_neg,map_neg (form g p),neg_apply,neg_neg,map_smul,map_smul (form g p),smul_apply,
    smul_eq_mul,smul_eq_mul,b]
  generalize √(form g p (H.slope p θ) (H.slope p θ)) = r at h hn
  rw [← h]
  field_simp

theorem proj_normal (v : E) : form g p (H.N p θ) (H.proj p θ v) = 0 := by
  rw [proj_apply,map_sub,map_smul,H.unit,smul_eq_mul,mul_one,sub_self]

/-- `χ = Π(∇N - k^♯)Π` as an endomorphism. -/
theorem chiEnd_eq : H.chiEnd p θ = (H.proj p θ).comp ((H.nabla (fun q => H.N q θ) p -
    (form g p).inverse.comp (form k p)).comp (H.proj p θ)) := by
  refine ContinuousLinearMap.ext fun X => H.metric.nondegenerate p ?_
  refine ContinuousLinearMap.ext fun Z => ?_
  change form g p (sharp g p (H.chi p θ X)) Z = form g p (H.proj p θ
    (H.nabla (fun q => H.N q θ) p (H.proj p θ X) - sharp g p (form k p (H.proj p θ X)))) Z
  rw [H.form_inverse,H.proj_pair,map_sub,sub_apply,H.form_inverse]
  rfl

/-! ### Coordinates -/

variable {χ : OpenPartialHomeomorph M E} {ψ : OpenPartialHomeomorph Sphere Plane₂} {q : M}
  {ν : Sphere}

/-- The phase in a product chart. -/
def hat (φ : M × Sphere → ℝ) (χ : OpenPartialHomeomorph M E)
    (ψ : OpenPartialHomeomorph Sphere Plane₂) (z : E × Plane₂) : ℝ := φ (χ.symm z.1,ψ.symm z.2)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
include H in
theorem hat_smooth (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hψ : ψ ∈ maximalAtlas (𝓡 2) ∞ Sphere)
    {z : E × Plane₂} (h₁ : z.1 ∈ χ.target) (h₂ : z.2 ∈ ψ.target) :
    ContDiffAt ℝ ∞ (hat φ χ ψ) z := by
  have hx : ContMDiffAt 𝓘(ℝ,E × Plane₂) 𝓢 ∞ (fun w : E × Plane₂ => χ.symm w.1) z :=
    (contMDiffAt_symm_of_mem_maximalAtlas hχ h₁).comp z contDiffAt_fst.contMDiffAt
  have hy : ContMDiffAt 𝓘(ℝ,E × Plane₂) (𝓡 2) ∞ (fun w : E × Plane₂ => ψ.symm w.2) z :=
    (contMDiffAt_symm_of_mem_maximalAtlas hψ h₂).comp z contDiffAt_snd.contMDiffAt
  exact (H.phase.contMDiffAt.comp z (hx.prodMk hy)).contDiffAt

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
include H in
/-- The phase at a fixed angle is smooth. -/
theorem phase_slice : ContMDiff 𝓢 𝓘(ℝ,ℝ) ∞ fun q => φ (q,θ) :=
  H.phase.comp (contMDiff_id.prodMk contMDiff_const)

theorem slope_coord (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hq : q ∈ χ.source) (hν : ν ∈ ψ.source) :
    differential hχ hq (H.slope q ν) = gradC (coefficients χ g) (hat φ χ ψ) (χ q,ψ ν) := by
  have hi := (H.metric.toSmoothMetric.chart_metric hχ).invertible _ (χ.map_source hq)
  apply hi.injective
  rw [gradC,hi.self_apply_inverse]
  refine ContinuousLinearMap.ext fun v => ?_
  let V : ∀ q : M, TangentSpace 𝓢 q := fun _ => (differential hχ hq).symm v
  have hv := vectorCoords_action hχ hq
    ((H.phase_slice ν).contMDiffAt.mdifferentiableAt (by simp)) V
  rw [vectorCoords_apply hχ hq,ContinuousLinearEquiv.apply_symm_apply] at hv
  have he : (fun x => hat φ χ ψ (x,ψ ν)) = (fun q => φ (q,ν)) ∘ χ.symm := funext fun x => by
    rw [hat,ψ.left_inv hν]
    rfl
  rw [coefficients_apply hχ hq,ContinuousLinearEquiv.symm_apply_apply,he,hv]
  exact H.slope_pair q ν _

theorem b_coord (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hq : q ∈ χ.source) (hν : ν ∈ ψ.source) :
    H.b q ν = lapseC (coefficients χ g) (hat φ χ ψ) (χ q,ψ ν) := by
  rw [lapseC,← H.slope_coord hχ hq hν,coefficients_apply hχ hq,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem N_coord (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hq : q ∈ χ.source) (hν : ν ∈ ψ.source) :
    differential hχ hq (H.N q ν) = normalC (coefficients χ g) (hat φ χ ψ) (χ q,ψ ν) := by
  rw [normalC,← H.slope_coord hχ hq hν,← H.b_coord hχ hq hν]
  exact (map_neg _ _).trans (congrArg _ (map_smul _ _ _))

include H in
theorem slopeC_pos (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hq : q ∈ χ.source) (hν : ν ∈ ψ.source) :
    0 < coefficients χ g (χ q) (gradC (coefficients χ g) (hat φ χ ψ) (χ q,ψ ν))
      (gradC (coefficients χ g) (hat φ χ ψ) (χ q,ψ ν)) := by
  rw [← H.slope_coord hχ hq hν,coefficients_apply hχ hq,ContinuousLinearEquiv.symm_apply_apply]
  exact H.slope_pos q ν

include H in
theorem normalC_at (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hψ : ψ ∈ maximalAtlas (𝓡 2) ∞ Sphere)
    (hq : q ∈ χ.source) (hν : ν ∈ ψ.source) :
    ContDiffAt ℝ ∞ (normalC (coefficients χ g) (hat φ χ ψ)) (χ q,ψ ν) :=
  letI := FiniteDimensional.complete ℝ E
  normalC_smooth (H.metric.toSmoothMetric.chart_metric hχ) (χ.map_source hq)
    (H.hat_smooth hχ hψ (χ.map_source hq) (ψ.map_source hν)) (H.slopeC_pos hχ hq hν)

include H in
theorem lapseC_at (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hψ : ψ ∈ maximalAtlas (𝓡 2) ∞ Sphere)
    (hq : q ∈ χ.source) (hν : ν ∈ ψ.source) :
    ContDiffAt ℝ ∞ (lapseC (coefficients χ g) (hat φ χ ψ)) (χ q,ψ ν) :=
  letI := FiniteDimensional.complete ℝ E
  lapseC_smooth (H.metric.toSmoothMetric.chart_metric hχ) (χ.map_source hq)
    (H.hat_smooth hχ hψ (χ.map_source hq) (ψ.map_source hν)) (H.slopeC_pos hχ hq hν)

/-- The coordinate components of N near a point of the chart. -/
theorem coords_N (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hq : q ∈ χ.source) (hν : ν ∈ ψ.source) :
    vectorCoords χ (fun q => H.N q ν) =ᶠ[𝓝 (χ q)]
      fun x => normalC (coefficients χ g) (hat φ χ ψ) (x,ψ ν) := by
  filter_upwards [χ.open_target.mem_nhds (χ.map_source hq)] with x hx
  obtain ⟨r,hr,rfl⟩ := χ.surjOn hx
  rw [vectorCoords_apply hχ hr]
  exact H.N_coord hχ hr hν

/-- N as a section of the tangent bundle. -/
def field : ∀ q : M, TangentSpace 𝓢 q := fun q => H.N q θ

/-- N is a smooth vector field on the slice. -/
theorem N_section : ContMDiffAt 𝓢 (𝓢).tangent ∞ (T% (H.field θ)) p := by
  have hχ : chartAt E p ∈ maximalAtlas 𝓢 ∞ M := chart_mem_maximalAtlas p
  have hψ : chartAt Plane₂ θ ∈ maximalAtlas (𝓡 2) ∞ Sphere := chart_mem_maximalAtlas θ
  have hp := mem_chart_source E p
  have hθ := mem_chart_source Plane₂ θ
  refine (vectorCoords_regularAt_iff hχ hp (k := ∞) (by simp)).mp ?_
  exact ((H.normalC_at hχ hψ hp hθ).comp (f := fun x : E => (x,chartAt Plane₂ θ θ)) _
    (contDiffAt_id.prodMk contDiffAt_const)).congr_of_eventuallyEq (H.coords_N hχ hp hθ)

/-- b is smooth on the slice. -/
theorem b_smooth : ContMDiffAt 𝓢 𝓘(ℝ,ℝ) ∞ (fun q => H.b q θ) p := by
  have hχ : chartAt E p ∈ maximalAtlas 𝓢 ∞ M := chart_mem_maximalAtlas p
  have hψ : chartAt Plane₂ θ ∈ maximalAtlas (𝓡 2) ∞ Sphere := chart_mem_maximalAtlas θ
  have hp := mem_chart_source E p
  have hθ := mem_chart_source Plane₂ θ
  have h := ((H.lapseC_at hχ hψ hp hθ).comp (f := fun x : E => (x,chartAt Plane₂ θ θ)) _
    (contDiffAt_id.prodMk contDiffAt_const)).contMDiffAt.comp p
      (contMDiffAt_of_mem_maximalAtlas hχ hp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E p).open_source.mem_nhds hp] with q hq
  exact H.b_coord hχ hq hθ

theorem nabla_coord (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hp : p ∈ χ.source) (hν : ν ∈ ψ.source)
    (u : E) : differential hχ hp (H.nabla (fun q => H.N q ν) p u) =
      fderiv ℝ (fun x => normalC (coefficients χ g) (hat φ χ ψ) (x,ψ ν)) (χ p)
        (differential hχ hp u) + christoffel (coefficients χ g) (χ p) (differential hχ hp u)
          (normalC (coefficients χ g) (hat φ χ ψ) (χ p,ψ ν)) := by
  have h := H.metric.toSmoothMetric.vectorDerivative_inChart (Y := H.field ν) hχ hp
    ((H.N_section p ν).mdifferentiableAt (by simp)) u
  have hc := H.coords_N hχ hp hν
  change _ = fderiv ℝ (vectorCoords χ fun q => H.N q ν) (χ p) (differential hχ hp u) +
    christoffel (coefficients χ g) (χ p) (differential hχ hp u) (differential hχ hp (H.N p ν)) at h
  rw [hc.fderiv_eq,H.N_coord hχ hp hν] at h
  exact h

/-! ### Dependence on the angle -/

theorem N_angle : ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ (fun ν => H.N p ν) θ := by
  have hχ : chartAt E p ∈ maximalAtlas 𝓢 ∞ M := chart_mem_maximalAtlas p
  have hψ : chartAt Plane₂ θ ∈ maximalAtlas (𝓡 2) ∞ Sphere := chart_mem_maximalAtlas θ
  have hp := mem_chart_source E p
  have hθ := mem_chart_source Plane₂ θ
  let A : E →L[ℝ] E := (differential hχ hp).symm.toContinuousLinearMap
  have h := (A.contDiff.contDiffAt.comp _ ((H.normalC_at hχ hψ hp hθ).comp
    (f := fun y : Plane₂ => (chartAt E p p,y)) _ (contDiffAt_const.prodMk contDiffAt_id)))
      |>.contMDiffAt.comp θ (contMDiffAt_of_mem_maximalAtlas hψ hθ)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt Plane₂ θ).open_source.mem_nhds hθ] with ν hν
  exact ((differential hχ hp).symm_apply_eq.mpr (H.N_coord hχ hp hν).symm).symm

theorem nabla_angle :
    ContMDiffAt (𝓡 2) 𝓘(ℝ,E →L[ℝ] E) ∞ (fun ν => H.nabla (fun q => H.N q ν) p) θ := by
  have hχ : chartAt E p ∈ maximalAtlas 𝓢 ∞ M := chart_mem_maximalAtlas p
  have hψ : chartAt Plane₂ θ ∈ maximalAtlas (𝓡 2) ∞ Sphere := chart_mem_maximalAtlas θ
  have hp := mem_chart_source E p
  have hθ := mem_chart_source Plane₂ θ
  let A : E →L[ℝ] E := (differential hχ hp).symm.toContinuousLinearMap
  let B : E →L[ℝ] E := (differential hχ hp).toContinuousLinearMap
  have hN := H.normalC_at hχ hψ hp hθ
  have hi : ContDiffAt ℝ ∞ (fun y : Plane₂ => (chartAt E p p,y)) (chartAt Plane₂ θ θ) :=
    contDiffAt_const.prodMk contDiffAt_id
  have h := ((contDiffAt_const (c := A)).clm_comp ((((partial_smooth hN).comp _ hi).add
    ((christoffel (coefficients (chartAt E p) g) (chartAt E p p)).flip.contDiff.contDiffAt.comp _
      (hN.comp _ hi))).clm_comp (contDiffAt_const (c := B)))).contMDiffAt.comp θ
        (contMDiffAt_of_mem_maximalAtlas hψ hθ)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt Plane₂ θ).open_source.mem_nhds hθ] with ν hν
  exact ContinuousLinearMap.ext fun u =>
    ((differential hχ hp).symm_apply_eq.mpr (H.nabla_coord p hχ hp hν u).symm).symm

theorem dlog_angle : ContMDiffAt (𝓡 2) 𝓘(ℝ,E →L[ℝ] ℝ) ∞ (fun ν => H.dlog p ν) θ := by
  have hχ : chartAt E p ∈ maximalAtlas 𝓢 ∞ M := chart_mem_maximalAtlas p
  have hψ : chartAt Plane₂ θ ∈ maximalAtlas (𝓡 2) ∞ Sphere := chart_mem_maximalAtlas θ
  have hp := mem_chart_source E p
  have hθ := mem_chart_source Plane₂ θ
  let B : E →L[ℝ] E := (differential hχ hp).toContinuousLinearMap
  have hb := H.lapseC_at hχ hψ hp hθ
  have h₀ : lapseC (coefficients (chartAt E p) g) (hat φ (chartAt E p) (chartAt Plane₂ θ))
      (chartAt E p p,chartAt Plane₂ θ θ) ≠ 0 := by
    rw [← H.b_coord hχ hp hθ]
    exact (H.b_pos p θ).ne'
  have h := (((partial_smooth (hb.log h₀)).comp (f := fun y : Plane₂ => (chartAt E p p,y)) _
    (contDiffAt_const.prodMk contDiffAt_id)).clm_comp (contDiffAt_const (c := B))).contMDiffAt.comp
      θ (contMDiffAt_of_mem_maximalAtlas hψ hθ)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt Plane₂ θ).open_source.mem_nhds hθ] with ν hν
  refine ContinuousLinearMap.ext fun u => ?_
  have hd : MDifferentiableAt 𝓢 𝓘(ℝ,ℝ) (fun q => Real.log (H.b q ν)) p :=
    ((Real.contDiffAt_log.mpr (H.b_pos p ν).ne').contMDiffAt (n := 1)).comp p
      ((H.b_smooth p ν).of_le (by simp)) |>.mdifferentiableAt one_ne_zero
  have hv := vectorCoords_action hχ hp hd (fun _ => u)
  rw [vectorCoords_apply hχ hp] at hv
  refine hv.symm.trans (congrArg (fun T : E →L[ℝ] ℝ => T (differential hχ hp u))
    (EventuallyEq.fderiv_eq ?_))
  filter_upwards [(chartAt E p).open_target.mem_nhds ((chartAt E p).map_source hp)] with x hx
  obtain ⟨r,hr,rfl⟩ := (chartAt E p).surjOn hx
  rw [Function.comp_apply,(chartAt E p).left_inv hr,H.b_coord hχ hr hν]

theorem proj_angle : ContMDiffAt (𝓡 2) 𝓘(ℝ,E →L[ℝ] E) ∞ (fun ν => H.proj p ν) θ := by
  have h : ContDiff ℝ ∞ fun n : E => ContinuousLinearMap.id ℝ E - (form g p n).smulRight n :=
    contDiff_const.sub ((form g p).contDiff.smulRight contDiff_id)
  exact h.contMDiff.contMDiffAt.comp θ (H.N_angle p θ)

theorem chiEnd_angle : ContMDiffAt (𝓡 2) 𝓘(ℝ,E →L[ℝ] E) ∞ (fun ν => H.chiEnd p ν) θ := by
  have h := (H.proj_angle p θ).clm_comp (((H.nabla_angle p θ).sub
    (contMDiffAt_const (c := (form g p).inverse.comp (form k p)))).clm_comp (H.proj_angle p θ))
  exact h.congr_of_eventuallyEq (.of_forall fun ν => H.chiEnd_eq p ν)

theorem zeta_angle : ContMDiffAt (𝓡 2) 𝓘(ℝ,E →L[ℝ] ℝ) ∞ (fun ν => H.zeta p ν) θ :=
  (((form k p).contDiff.contMDiff.contMDiffAt.comp θ (H.N_angle p θ)).clm_comp
    (H.proj_angle p θ)).add ((H.dlog_angle p θ).clm_comp (H.proj_angle p θ))

/-! ### Interchange of the spatial and the angular derivative -/

/-- `d_ωN[v]` as a section of the tangent bundle, with v fixed across the slice. -/
def fieldW (v : planeAt θ) : ∀ q : M, TangentSpace 𝓢 q := fun q => H.W q θ v

include H in
theorem curve_smooth (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hψ : ψ ∈ maximalAtlas (𝓡 2) ∞ Sphere)
    (hq : q ∈ χ.source) (hν : ν ∈ ψ.source) (v : planeAt ν) : ContDiffAt ℝ ∞ (fun z : E × ℝ =>
      normalC (coefficients χ g) (hat φ χ ψ) (z.1,ψ (line ν v z.2))) (χ q,0) := by
  have hl : ContDiffAt ℝ ∞ (fun s => ψ (line ν v s)) 0 :=
    ((contMDiffAt_of_mem_maximalAtlas hψ
      (show line ν v 0 ∈ ψ.source by rwa [line_zero])).comp 0 (line_smooth ν v)).contDiffAt
  have hN := H.normalC_at hχ hψ hq hν
  rw [show (χ q,ψ ν) = (χ q,ψ (line ν v 0)) by rw [line_zero]] at hN
  exact hN.comp (f := fun z : E × ℝ => (z.1,ψ (line ν v z.2))) (χ q,0)
    (contDiffAt_fst.prodMk (ContDiffAt.comp (χ q,0) (g := fun s => ψ (line ν v s)) hl
      contDiffAt_snd))

theorem W_coord (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hq : q ∈ χ.source) (hν : ν ∈ ψ.source)
    (v : planeAt ν) : HasDerivAt (fun s => normalC (coefficients χ g) (hat φ χ ψ)
      (χ q,ψ (line ν v s))) (differential hχ hq (H.W q ν v)) 0 := by
  let B : E →L[ℝ] E := (differential hχ hq).toContinuousLinearMap
  have h := line_deriv ((H.N_angle q ν).mdifferentiableAt (by simp)) v
  refine (B.hasFDerivAt.comp_hasDerivAt 0 h).congr_of_eventuallyEq ?_
  filter_upwards [(line_continuous ν v).eventually_mem
    (ψ.open_source.mem_nhds (show line ν v 0 ∈ ψ.source by rwa [line_zero]))] with s hs
  exact (H.N_coord hχ hq hs).symm

theorem coords_W (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hq : q ∈ χ.source) (hν : ν ∈ ψ.source)
    (v : planeAt ν) : vectorCoords χ (H.fieldW ν v) =ᶠ[𝓝 (χ q)] fun x =>
      deriv (fun s => normalC (coefficients χ g) (hat φ χ ψ) (x,ψ (line ν v s))) 0 := by
  filter_upwards [χ.open_target.mem_nhds (χ.map_source hq)] with x hx
  obtain ⟨r,hr,rfl⟩ := χ.surjOn hx
  rw [vectorCoords_apply hχ hr,(H.W_coord hχ hr hν v).deriv]
  rfl

/-- `d_ωN[v]` is a smooth vector field on the slice. -/
theorem W_section (v : planeAt θ) :
    ContMDiffAt 𝓢 (𝓢).tangent ∞ (T% (H.fieldW θ v)) p := by
  have hχ : chartAt E p ∈ maximalAtlas 𝓢 ∞ M := chart_mem_maximalAtlas p
  have hψ : chartAt Plane₂ θ ∈ maximalAtlas (𝓡 2) ∞ Sphere := chart_mem_maximalAtlas θ
  have hp := mem_chart_source E p
  have hθ := mem_chart_source Plane₂ θ
  refine (vectorCoords_regularAt_iff hχ hp (k := ∞) (by simp)).mp ?_
  have hs := (H.curve_smooth hχ hψ hp hθ v).comp (f := fun w : ℝ × E => (w.2,w.1))
    (0,chartAt E p p) (contDiffAt_snd.prodMk contDiffAt_fst)
  exact (((partial_smooth hs).comp (f := fun x : E => ((0:ℝ),x)) (chartAt E p p)
    (contDiffAt_const.prodMk contDiffAt_id)).clm_apply
      (contDiffAt_const (c := (1:ℝ)))).congr_of_eventuallyEq (H.coords_W hχ hp hθ v)

/-- `d_ω(∇_X N)[v] = ∇_X W`, since the Christoffel symbols do not depend on the angle. -/
theorem nabla_rate (v : planeAt θ) (X : E) :
    HasDerivAt (fun s => H.nabla (fun q => H.N q (line θ v s)) p X)
      (H.nabla (fun q => H.W q θ v) p X) 0 := by
  have hχ : chartAt E p ∈ maximalAtlas 𝓢 ∞ M := chart_mem_maximalAtlas p
  have hψ : chartAt Plane₂ θ ∈ maximalAtlas (𝓡 2) ∞ Sphere := chart_mem_maximalAtlas θ
  have hp := mem_chart_source E p
  have hθ := mem_chart_source Plane₂ θ
  let u : E := differential hχ hp X
  let Γ := christoffel (coefficients (chartAt E p) g) (chartAt E p p) u
  let A : E →L[ℝ] E := (differential hχ hp).symm.toContinuousLinearMap
  have h₁ := mixed_param ((H.curve_smooth hχ hψ hp hθ v).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
  have h₂ := ((ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp_hasDerivAt 0 h₁).add
    (Γ.hasFDerivAt.comp_hasDerivAt 0 (H.W_coord hχ hp hθ v))
  have h₃ := A.hasFDerivAt.comp_hasDerivAt 0 h₂
  have hc := H.metric.toSmoothMetric.vectorDerivative_inChart (Y := H.fieldW θ v) hχ hp
    ((H.W_section p θ v).mdifferentiableAt (by simp)) X
  rw [(H.coords_W hχ hp hθ v).fderiv_eq] at hc
  refine (h₃.congr_deriv ((differential hχ hp).symm_apply_eq.mpr hc.symm)).congr_of_eventuallyEq ?_
  filter_upwards [(line_continuous θ v).eventually_mem ((chartAt Plane₂ θ).open_source.mem_nhds
    (show line θ v 0 ∈ (chartAt Plane₂ θ).source by rwa [line_zero]))] with s hs
  exact ((differential hχ hp).symm_apply_eq.mpr (H.nabla_coord p hχ hp hs X).symm).symm

/-! ### The normal identity -/

/-- `g(∇_Y N,N) = 0`. -/
theorem nabla_unit (Y : E) :
    form g p (H.nabla (fun q => H.N q θ) p Y) (H.N p θ) = 0 := by
  have hd := (H.N_section p θ).mdifferentiableAt (by simp)
  have h := H.metric.toSmoothMetric.cov_compatible (fun _ => Y) hd hd
  have he : (fun q => g q (H.field θ q) (H.field θ q)) = fun _ => (1:ℝ) :=
    funext fun q => H.unit q θ
  have h₀ : act (fun _ => Y) (fun q => g q (H.field θ q) (H.field θ q)) p = 0 := by
    rw [he]
    change mfderiv 𝓢 𝓘(ℝ,ℝ) (fun _ : M => (1:ℝ)) p Y = 0
    rw [mfderiv_const]
    rfl
  have h' : form g p (H.nabla (fun q => H.N q θ) p Y) (H.N p θ) +
      form g p (H.N p θ) (H.nabla (fun q => H.N q θ) p Y) = 0 := h.symm.trans h₀
  rw [H.form_symm p (H.N p θ)] at h'
  linarith

/-- `g(∇_N N,Z) = -Z(log b)` for Z orthogonal to N, by the symmetry of the Hessian. -/
theorem nabla_normal {Z : E} (hZ : form g p Z (H.N p θ) = 0) :
    form g p (H.nabla (fun q => H.N q θ) p (H.N p θ)) Z = -H.dlog p θ Z := by
  let f : M → ℝ := fun q => -Real.exp (-Real.log (H.b q θ))
  have hf (q : M) : f q = -(H.b q θ)⁻¹ := by
    change -Real.exp (-Real.log (H.b q θ)) = _
    rw [Real.exp_neg,Real.exp_log (H.b_pos q θ)]
  have hl : MDifferentiableAt 𝓢 𝓘(ℝ,ℝ) (fun q => Real.log (H.b q θ)) p :=
    ((Real.contDiffAt_log.mpr (H.b_pos p θ).ne').contMDiffAt (n := 1)).comp p
      ((H.b_smooth p θ).of_le (by simp)) |>.mdifferentiableAt one_ne_zero
  have hr : HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-Real.log (H.b p θ)))
      (Real.log (H.b p θ)) :=
    ((Real.hasDerivAt_exp _).comp _ (hasDerivAt_neg (Real.log (H.b p θ)))).neg.congr_deriv
      (by ring)
  have hm : HasMFDerivAt 𝓢 𝓘(ℝ,ℝ) f p
      ((ContinuousLinearMap.toSpanSingleton ℝ (Real.exp (-Real.log (H.b p θ)))).comp
        (H.dlog p θ)) := HasMFDerivAt.comp (g := fun t : ℝ => -Real.exp (-t)) p
          hr.hasFDerivAt.hasMFDerivAt hl.hasMFDerivAt
  have hd (Y : E) : mvfderiv 𝓢 f p Y = (H.b p θ)⁻¹ * H.dlog p θ Y := by
    change (mfderiv 𝓢 𝓘(ℝ,ℝ) f p : E →L[ℝ] ℝ) Y = _
    rw [hm.mfderiv]
    change H.dlog p θ Y * Real.exp (-Real.log (H.b p θ)) = _
    rw [Real.exp_neg,Real.exp_log (H.b_pos p θ),mul_comm]
  have hs : (gradient 𝓢 g fun q => φ (q,θ)) = f • H.field θ := funext fun q => by
    change H.slope q θ = f q • H.N q θ
    rw [hf,neg_smul,H.slope_eq]
  have hN := (H.N_section p θ).mdifferentiableAt (by simp)
  have hk (Y T : E) : form g p (H.nabla (fun q => H.N q θ) p Y) T * -(H.b p θ)⁻¹ +
      (H.b p θ)⁻¹ * H.dlog p θ Y * form g p (H.N p θ) T = form g p
        (H.metric.toSmoothMetric.vectorDerivative (gradient 𝓢 g fun q => φ (q,θ)) p Y) T := by
    have h := Current.tangent_leibniz H.metric.toSmoothMetric hm.mdifferentiableAt hN Y
    rw [hs,h,hd,hf]
    change _ = form g p (-(H.b p θ)⁻¹ • H.nabla (fun q => H.N q θ) p Y +
      ((H.b p θ)⁻¹ * H.dlog p θ Y) • H.N p θ) T
    rw [map_add,map_smul,map_smul,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  have hh := Coarea.symmetric_gradient H.metric.toSmoothMetric
    (Coarea.scalar_of_boundaryless (H.phase_slice θ)) p (H.N p θ) Z
  have h₁ := (hk (H.N p θ) Z).trans (hh.trans (hk Z (H.N p θ)).symm)
  rw [H.form_symm p (H.N p θ) Z,hZ,H.unit,H.nabla_unit p θ Z] at h₁
  have hb := (H.b_pos p θ).ne'
  field_simp at h₁
  linarith

theorem chiEnd_pair (X Y : E) : form g p (H.chiEnd p θ X) Y = H.chi p θ X Y :=
  DFunLike.congr_fun (H.form_inverse p (H.chi p θ X)) Y

/-- The first identity: `∇_Y N = χY + k(Y,·)^♯ - k(Y,N)N - g(Y,N)ζ_Σ^♯`. -/
theorem nabla_eq (Y : E) : H.nabla (fun q => H.N q θ) p Y =
    H.chiEnd p θ Y + sharp g p (form k p Y) - form k p Y (H.N p θ) • H.N p θ -
      form g p Y (H.N p θ) • sharp g p (H.zeta p θ) := by
  refine H.metric.nondegenerate p (ContinuousLinearMap.ext fun Z => ?_)
  change form g p _ Z = form g p _ Z
  have hk (u v : E) : form k p u v = form k p v u := H.symm p u v
  have h₀ : form g p (H.proj p θ Z) (H.N p θ) = 0 :=
    (H.form_symm p _ _).trans (H.proj_normal p θ Z)
  have h₁ := H.nabla_normal p θ h₀
  have h₂ : form g p (H.nabla (fun q => H.N q θ) p (H.proj p θ Y)) (H.proj p θ Z) =
      form g p (H.nabla (fun q => H.N q θ) p Y) Z +
        form g p Y (H.N p θ) * H.dlog p θ (H.proj p θ Z) := by
    have h₃ : form g p (H.nabla (fun q => H.N q θ) p Y) (H.proj p θ Z) =
        form g p (H.nabla (fun q => H.N q θ) p Y) Z := by
      rw [H.proj_apply p θ Z,map_sub,map_smul,H.nabla_unit,smul_zero,sub_zero]
    rw [H.proj_apply p θ Y,map_sub,map_smul,map_sub (form g p),map_smul (form g p),sub_apply,
      smul_apply,smul_eq_mul,h₁,h₃,H.form_symm p (H.N p θ) Y]
    ring
  have h₄ : form k p (H.proj p θ Y) (H.proj p θ Z) = form k p Y Z -
      form k p Y (H.N p θ) * form g p (H.N p θ) Z -
        form g p Y (H.N p θ) * form k p (H.N p θ) (H.proj p θ Z) := by
    rw [H.proj_apply p θ Y,map_sub (form k p),map_smul (form k p),sub_apply,smul_apply,
      smul_eq_mul,H.form_symm p (H.N p θ) Y,H.proj_apply p θ Z,map_sub,map_smul,smul_eq_mul]
    ring
  have h₅ : H.chi p θ Y Z = form g p (H.nabla (fun q => H.N q θ) p (H.proj p θ Y))
      (H.proj p θ Z) - form k p (H.proj p θ Y) (H.proj p θ Z) := rfl
  have h₆ : H.zeta p θ Z = form k p (H.N p θ) (H.proj p θ Z) + H.dlog p θ (H.proj p θ Z) := rfl
  simp only [map_sub,map_add,map_smul,sub_apply,add_apply,smul_apply,smul_eq_mul,H.form_inverse,
    H.chiEnd_pair]
  rw [h₅,h₆,h₂,h₄]
  ring

/-- `(d_ωΠ[v])Z = -g(W,Z)N - g(N,Z)W`. -/
theorem proj_rate (v : planeAt θ) (Z : E) : angularD (fun ν => H.proj p ν) θ v Z =
    -(form g p (H.W p θ v) Z • H.N p θ) - form g p (H.N p θ) Z • H.W p θ v := by
  have hN := line_deriv ((H.N_angle p θ).mdifferentiableAt (by simp)) v
  have hP := (ContinuousLinearMap.apply ℝ E Z).hasFDerivAt.comp_hasDerivAt 0
    (line_deriv ((H.proj_angle p θ).mdifferentiableAt (by simp)) v)
  have hg := ((form g p).flip Z).hasFDerivAt.comp_hasDerivAt 0 hN
  have h := (hg.smul hN).const_sub Z
  refine hP.unique (h.congr_deriv ?_)
  change -(form g p (H.N p (line θ v 0)) Z • H.W p θ v +
    form g p (H.W p θ v) Z • H.N p (line θ v 0)) = _
  rw [line_zero]
  abel

/-- `(d_ωχ[v])X = U(X) - χ(X,W)N` for X orthogonal to N. -/
theorem chi_rate (v : planeAt θ) {X : E} (hX : form g p X (H.N p θ) = 0) :
    angularD (fun ν => H.chiEnd p ν) θ v X =
      H.U p θ v X - H.chi p θ X (H.W p θ v) • H.N p θ := by
  have hP := line_deriv ((H.proj_angle p θ).mdifferentiableAt (by simp)) v
  have hC := line_deriv ((H.chiEnd_angle p θ).mdifferentiableAt (by simp)) v
  have hi (ν : Sphere) : H.chiEnd p ν = (H.proj p ν).comp ((H.chiEnd p ν).comp (H.proj p ν)) := by
    have hp : (H.proj p ν).comp (H.proj p ν) = H.proj p ν := ContinuousLinearMap.ext fun Z =>
      H.proj_eq p ν ((H.form_symm p _ _).trans (H.proj_normal p ν Z))
    rw [H.chiEnd_eq]
    simp only [ContinuousLinearMap.comp_assoc,hp]
    rw [← ContinuousLinearMap.comp_assoc (H.proj p ν) (H.proj p ν),hp]
  have h := hC.unique ((hP.clm_comp (hC.clm_comp hP)).congr_of_eventuallyEq
    (.of_forall fun s => hi (line θ v s)))
  have hx := DFunLike.congr_fun h X
  have hn : form g p (H.N p θ) (H.chiEnd p θ X) = 0 := by
    rw [hi]
    exact H.proj_normal p θ _
  have hc : H.chiEnd p θ (H.N p θ) = 0 := by
    have h0 : H.proj p θ (H.N p θ) = 0 := by rw [proj_apply,H.unit,one_smul,sub_self]
    rw [hi,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h0,map_zero,map_zero]
  have hX' : form g p (H.N p θ) X = 0 := (H.form_symm p _ _).trans hX
  rw [line_zero] at hx
  refine hx.trans ?_
  change angularD (fun ν => H.proj p ν) θ v (H.chiEnd p θ (H.proj p θ X)) +
    H.proj p θ (angularD (fun ν => H.chiEnd p ν) θ v (H.proj p θ X) +
      H.chiEnd p θ (angularD (fun ν => H.proj p ν) θ v X)) = _
  rw [H.proj_eq p θ hX,H.proj_rate,H.proj_rate,hn,hX',zero_smul,sub_zero,sub_zero,
    map_neg,map_smul,hc,smul_zero,neg_zero,add_zero,H.form_symm p (H.W p θ v),H.chiEnd_pair]
  change _ = H.proj p θ (angularD (fun ν => H.chiEnd p ν) θ v (H.proj p θ X)) - _
  rw [H.proj_eq p θ hX]
  abel

/-- `g(N,W) = 0`. -/
theorem W_normal (v : planeAt θ) : form g p (H.N p θ) (H.W p θ v) = 0 := by
  have hN := line_deriv ((H.N_angle p θ).mdifferentiableAt (by simp)) v
  have h := ((form g p).hasFDerivAt.comp_hasDerivAt 0 hN).clm_apply hN
  have hc : HasDerivAt (fun _ : ℝ => (1:ℝ)) 0 0 := hasDerivAt_const _ _
  have hu := h.unique (hc.congr_of_eventuallyEq (.of_forall fun s => H.unit p (line θ v s)))
  change form g p (H.W p θ v) (H.N p (line θ v 0)) +
    form g p (H.N p (line θ v 0)) (H.W p θ v) = 0 at hu
  rw [line_zero,H.form_symm p (H.W p θ v)] at hu
  linarith

/-- The second identity: `∇_X W = U(X) - κ(X)W - g(X,W)ζ_Σ^♯ - θ(X,W)N` for X orthogonal to N. -/
theorem nabla_angular (v : planeAt θ) {X : E} (hX : form g p X (H.N p θ) = 0) :
    H.nabla (fun q => H.W q θ v) p X = H.U p θ v X - H.kappa p θ X • H.W p θ v -
      form g p X (H.W p θ v) • sharp g p (H.zeta p θ) - H.theta p θ X (H.W p θ v) • H.N p θ := by
  have hN := line_deriv ((H.N_angle p θ).mdifferentiableAt (by simp)) v
  have hC := (ContinuousLinearMap.apply ℝ E X).hasFDerivAt.comp_hasDerivAt 0
    (line_deriv ((H.chiEnd_angle p θ).mdifferentiableAt (by simp)) v)
  have hz := (form g p).inverse.hasFDerivAt.comp_hasDerivAt 0
    (line_deriv ((H.zeta_angle p θ).mdifferentiableAt (by simp)) v)
  have h := ((hC.add_const (sharp g p (form k p X))).sub
    (((form k p X).hasFDerivAt.comp_hasDerivAt 0 hN).smul hN)).sub
      (((form g p X).hasFDerivAt.comp_hasDerivAt 0 hN).smul hz)
  have hu := (H.nabla_rate p θ v X).unique (h.congr_of_eventuallyEq
    (.of_forall fun s => H.nabla_eq p (line θ v s) X))
  have hw : form g p (H.W p θ v) (H.N p θ) = 0 := (H.form_symm p _ _).trans (H.W_normal p θ v)
  have hc : H.chi p θ X (H.W p θ v) = H.theta p θ X (H.W p θ v) - form k p X (H.W p θ v) := by
    change H.theta p θ (H.proj p θ X) (H.proj p θ (H.W p θ v)) -
      form k p (H.proj p θ X) (H.proj p θ (H.W p θ v)) = _
    rw [H.proj_eq p θ hX,H.proj_eq p θ hw]
  have hk : H.kappa p θ X = form k p X (H.N p θ) := by
    change form k p (H.N p θ) (H.proj p θ X) = _
    rw [H.proj_eq p θ hX]
    exact H.symm p _ _
  refine hu.trans ?_
  change angularD (fun ν => H.chiEnd p ν) θ v X - (form k p X (H.N p (line θ v 0)) • H.W p θ v +
    form k p X (H.W p θ v) • H.N p (line θ v 0)) - (form g p X (H.N p (line θ v 0)) •
      (form g p).inverse (angularD (fun ν => H.zeta p ν) θ v) +
        form g p X (H.W p θ v) • sharp g p (H.zeta p (line θ v 0))) = _
  rw [line_zero,hX,zero_smul,zero_add,H.chi_rate p θ v hX,hc,hk,sub_smul]
  abel

/-- `st:xp-s115:slice-tangent`. Both identities at every point, angle and angular direction. The
direction v is fixed across the slice in the derivative of `W = d_ωN[v]`. -/
theorem slice_tangent (H : Data g k φ) (p : M) (θ : Sphere) :
    (∀ Y : E, H.nabla (fun q => H.N q θ) p Y = H.chiEnd p θ Y + sharp g p (form k p Y) -
      form k p Y (H.N p θ) • H.N p θ - form g p Y (H.N p θ) • sharp g p (H.zeta p θ)) ∧
    ∀ (v : planeAt θ) (X : E), form g p X (H.N p θ) = 0 →
      H.nabla (fun q => H.W q θ v) p X = H.U p θ v X - H.kappa p θ X • H.W p θ v -
        form g p X (H.W p θ v) • sharp g p (H.zeta p θ) -
          H.theta p θ X (H.W p θ v) • H.N p θ :=
  ⟨H.nabla_eq p θ,fun v _ hX => H.nabla_angular p θ v hX⟩

end Data

end Curvature.Optical.PhaseSlab.SliceTangent
