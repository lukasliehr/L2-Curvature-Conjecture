import Curvature.Dispersive.Phase.Regularity

/-!
# Null identities

Lemma `st:dispersive:null`. The eikonal equation gives Du = b⁻¹L with N a unit
slice vector. At a fixed point the spacetime differential of u is a smooth curve of
covectors along `line`, whose derivative is the differential of f_v = d_ωu[v].
Differentiating b Tu = −1, b∇u = N and g(N,N) = 1 gives the identities in (b),
at interior points and at included faces.
-/

open Filter Set Module Manifold
open scoped Manifold Topology ContDiff RealInnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Curvature.Dispersive.PhaseFamily

open Angular (Sphere Space planeAt)
open Coarea (sliceGradient)

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} {o : DivCurl.TimeOrientation I g} {u : M × Sphere → ℝ}
    (h : PhaseFamily (V := V) I g J t P j o u) {p : M} {θ : Sphere}
include h

theorem Tu_neg (p : M) (θ : Sphere) : h.Tu p θ < 0 := h.negative p θ

theorem b_pos (p : M) (θ : Sphere) : 0 < h.b p θ :=
  neg_pos.mpr (inv_neg''.mpr (h.Tu_neg p θ))

theorem Tu_eq (p : M) (θ : Sphere) : h.Tu p θ = -(h.b p θ)⁻¹ := by
  rw [b,inv_neg,inv_inv,neg_neg]

theorem smooth_at (θ : Sphere) : SmoothScalar I (fun q => u (q,θ)) := by
  intro p a hp
  obtain ⟨F,D,R⟩ := exists_rep h.smooth_u hp θ
  exact ⟨_,_,R.at_angle (mem_extChartAt_source θ) R.mem⟩

/-- Every angular derivative is smooth on the slab, up to the boundary. -/
theorem smooth_label (θ : Sphere) (v : planeAt θ) : SmoothScalar I (h.label θ v) := by
  intro p a hp
  obtain ⟨F,D,R⟩ := exists_rep h.smooth_u hp θ
  exact ⟨_,_,R.label v⟩

theorem angle_smooth (p : M) : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun ν => u (p,ν)) := by
  intro θ
  obtain ⟨F,D,R⟩ := exists_rep h.smooth_u (mem_extChartAt_source (I := I) p) θ
  exact R.angle_smooth

theorem grad_tangent (p : M) (θ : Sphere) : mvfderiv I t p (h.grad p θ) = 0 :=
  sliceGradient_tangent h.toTemporalSlab _ p

theorem N_tangent (p : M) (θ : Sphere) : mvfderiv I t p (h.N p θ) = 0 := by
  rw [N,map_smul,h.grad_tangent,smul_zero]

theorem N_perp (p : M) (θ : Sphere) : g p (h.T p) (h.N p θ) = 0 :=
  (time_perp_iff h.toTemporalSlab p _).mpr (h.N_tangent p θ)

theorem grad_sq (p : M) (θ : Sphere) : g p (h.grad p θ) (h.grad p θ) = (h.Tu p θ)^2 := by
  have he := h.null p θ
  rw [gradient_split (t := t) (fun q => u (q,θ)) p] at he
  change g p (-(h.Tu p θ) • h.T p + h.grad p θ) (-(h.Tu p θ) • h.T p + h.grad p θ) = 0 at he
  have hs : g p (h.grad p θ) (h.T p) = 0 :=
    (h.metric.symm p _ _).trans (sliceGradient_perp h.toTemporalSlab _ p)
  have hs' : g p (h.T p) (h.grad p θ) = 0 := sliceGradient_perp h.toTemporalSlab _ p
  have ht : g p (h.T p) (h.T p) = -1 := h.unit p
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hs,hs',ht] at he
  linarith

theorem N_unit (p : M) (θ : Sphere) : g p (h.N p θ) (h.N p θ) = 1 := by
  rw [N,map_smul (g p),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,h.grad_sq,h.Tu_eq]
  have hb := (h.b_pos p θ).ne'
  field_simp

theorem grad_eq (p : M) (θ : Sphere) : h.grad p θ = (h.b p θ)⁻¹ • h.N p θ := by
  rw [N,inv_smul_smul₀ (h.b_pos p θ).ne']

/-- Lemma `st:dispersive:null` (a), second identity. -/
theorem gradient_eq (p : M) (θ : Sphere) :
    gradient I g (fun q => u (q,θ)) p = (h.b p θ)⁻¹ • h.L p θ := by
  rw [gradient_split (t := t) (fun q => u (q,θ)) p]
  change -(h.Tu p θ) • h.T p + h.grad p θ = _
  rw [h.Tu_eq,neg_neg,h.grad_eq,L,smul_add]

theorem L_null (p : M) (θ : Sphere) : g p (h.L p θ) (h.L p θ) = 0 := by
  have ht : g p (h.T p) (h.T p) = -1 := h.unit p
  simp only [L,map_add,add_apply,ht,h.N_unit,h.N_perp,h.metric.symm p (h.N p θ) (h.T p)]
  norm_num

theorem L_u (p : M) (θ : Sphere) : mvfderiv I (fun q => u (q,θ)) p (h.L p θ) = 0 := by
  rw [← h.metric.toSmoothMetric.gradient_pairing,h.gradient_eq,map_smul,smul_apply,h.L_null,
    smul_zero]

theorem L_time (p : M) (θ : Sphere) : h.n p * mvfderiv I t p (h.L p θ) = 1 := by
  rw [L,map_add,h.N_tangent,add_zero,time_normal h.toTemporalSlab,
    mul_inv_cancel₀ (h.lapse_pos p).ne']

/-- Lemma `st:dispersive:null` (a). -/
theorem null_identities (p : M) (θ : Sphere) :
    Coarea.vectorLength g (h.N p θ) = 1 ∧
    gradient I g (fun q => u (q,θ)) p = (h.b p θ)⁻¹ • h.L p θ ∧
    g p (h.L p θ) (h.L p θ) = 0 ∧
    mvfderiv I (fun q => u (q,θ)) p (h.L p θ) = 0 ∧
    h.n p * mvfderiv I t p (h.L p θ) = 1 :=
  ⟨by rw [Coarea.vectorLength,h.N_unit,Real.sqrt_one],h.gradient_eq p θ,h.L_null p θ,
    h.L_u p θ,h.L_time p θ⟩

/-- The clock normal in the model space. -/
private def normalE (_ : PhaseFamily (V := V) I g J t P j o u) (p : M) : E := normal I g t p

/-- The linear map from the spacetime differential to the slice gradient. -/
private def raise (p : M) : (E →L[ℝ] ℝ) →L[ℝ] E :=
  let A : (E →L[ℝ] ℝ) →L[ℝ] E := (g p).inverse
  A + (ContinuousLinearMap.apply ℝ ℝ (h.normalE p)).smulRight (h.normalE p)

private def differential (_ : PhaseFamily (V := V) I g J t P j o u) (p : M) (ν : Sphere) :
    E →L[ℝ] ℝ := mvfderiv I (fun q => u (q,ν)) p

private theorem differential_smooth (p : M) :
    ContMDiff (𝓡 2) 𝓘(ℝ,E →L[ℝ] ℝ) ∞ (h.differential p) := by
  intro θ
  obtain ⟨F,D,R⟩ := exists_rep h.smooth_u (mem_extChartAt_source (I := I) p) θ
  exact R.differential_smooth

private theorem differential_deriv (p : M) (θ : Sphere) (v : planeAt θ) :
    HasDerivAt (fun s => h.differential p (line θ v s)) (mvfderiv I (h.label θ v) p) 0 := by
  obtain ⟨F,D,R⟩ := exists_rep h.smooth_u (mem_extChartAt_source (I := I) p) θ
  exact R.mixed v

theorem Tu_angle (p : M) : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (h.Tu p) :=
  (ContinuousLinearMap.apply ℝ ℝ (h.normalE p)).contMDiff.comp
    (h.differential_smooth p)

theorem grad_angle (p : M) :
    ContMDiff (M' := E) (𝓡 2) 𝓘(ℝ,E) ∞ (h.grad p) :=
  (h.raise p).contMDiff.comp (h.differential_smooth p)

/-- At a fixed point the null lapse is smooth in the angle. -/
theorem b_angle (p : M) : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (h.b p) := by
  intro θ
  have hd : ContDiffAt ℝ ∞ (fun x : ℝ => -x⁻¹) (h.Tu p θ) :=
    (contDiffAt_inv ℝ (h.Tu_neg p θ).ne).neg
  exact hd.contMDiffAt.comp θ (h.Tu_angle p θ)

/-- At a fixed point the unit normal is smooth in the angle, as a map into the
tangent space there. -/
theorem N_angle (p : M) : ContMDiff (M' := E) (𝓡 2) 𝓘(ℝ,E) ∞ (h.N p) :=
  (h.b_angle p).smul (h.grad_angle p)

variable (p) (v : planeAt θ)

theorem Tu_line : HasDerivAt (fun s => h.Tu p (line θ v s))
    (mvfderiv I (h.label θ v) p (h.T p)) 0 :=
  (ContinuousLinearMap.apply ℝ ℝ (h.normalE p)).hasFDerivAt.comp_hasDerivAt
    (0:ℝ) (h.differential_deriv p θ v)

theorem grad_line : HasDerivAt (F := E) (fun s => h.grad p (line θ v s))
    (sliceGradient I g t (h.label θ v) p) 0 :=
  (h.raise p).hasFDerivAt.comp_hasDerivAt (0:ℝ) (h.differential_deriv p θ v)

theorem b_line : HasDerivAt (fun s => h.b p (line θ v s)) (h.db p θ v) 0 :=
  line_deriv ((h.b_angle p θ).mdifferentiableAt (by simp)) v

theorem N_line : HasDerivAt (F := E) (fun s => h.N p (line θ v s)) (h.dN p θ v) 0 :=
  line_deriv ((h.N_angle p θ).mdifferentiableAt (by simp)) v

theorem T_label : mvfderiv I (h.label θ v) p (h.T p) = (h.b p θ)⁻¹^2 * h.db p θ v := by
  have hc := (h.b_line p v).mul (h.Tu_line p v)
  have he : (fun s => h.b p (line θ v s)) * (fun s => h.Tu p (line θ v s)) = fun _ => -1 := by
    funext s
    rw [Pi.mul_apply,h.Tu_eq,mul_neg,mul_inv_cancel₀ (h.b_pos _ _).ne']
  rw [he] at hc
  have hz := hc.unique (hasDerivAt_const (0:ℝ) (-1:ℝ))
  rw [line_zero,h.Tu_eq] at hz
  have hb := (h.b_pos p θ).ne'
  field_simp at hz ⊢
  linarith

theorem grad_label : sliceGradient I g t (h.label θ v) p =
    -((h.b p θ)⁻¹^2 * h.db p θ v) • h.N p θ + (h.b p θ)⁻¹ • h.dN p θ v := by
  have hc := (h.b_line p v).smul (h.grad_line p v)
  have he := hc.unique (h.N_line p v)
  rw [line_zero] at he
  have hb := (h.b_pos p θ).ne'
  change h.b p θ • sliceGradient I g t (h.label θ v) p + h.db p θ v • h.grad p θ =
    h.dN p θ v at he
  rw [← he,h.grad_eq,smul_add,smul_smul,smul_smul,smul_smul,inv_mul_cancel₀ hb,one_smul]
  module

/-- The derivative of a unit normal in the angle is tangent to the slice. -/
theorem dN_tangent : mvfderiv I t p (h.dN p θ v) = 0 := by
  let A : E →L[ℝ] ℝ := mvfderiv I t p
  have hc : HasDerivAt (fun s => mvfderiv I t p (h.N p (line θ v s)))
      (mvfderiv I t p (h.dN p θ v)) 0 :=
    A.hasFDerivAt.comp_hasDerivAt (0:ℝ) (h.N_line p v)
  have he : (fun s => mvfderiv I t p (h.N p (line θ v s))) = fun _ => 0 :=
    funext fun s => h.N_tangent p _
  rw [he] at hc
  exact hc.unique (hasDerivAt_const (0:ℝ) (0:ℝ))

theorem N_dN : g p (h.N p θ) (h.dN p θ v) = 0 := by
  let G : E →L[ℝ] E →L[ℝ] ℝ := g p
  have hc : HasDerivAt (fun s => g p (h.N p (line θ v s)) (h.N p (line θ v s)))
      (g p (h.dN p θ v) (h.N p (line θ v 0)) + g p (h.N p (line θ v 0)) (h.dN p θ v)) 0 :=
    (G.hasFDerivAt.comp_hasDerivAt (0:ℝ) (h.N_line p v)).clm_apply (h.N_line p v)
  have he : (fun s => g p (h.N p (line θ v s)) (h.N p (line θ v s))) = fun _ => 1 :=
    funext fun s => h.N_unit p _
  rw [he] at hc
  have hz := hc.unique (hasDerivAt_const (0:ℝ) (1:ℝ))
  rw [line_zero,h.metric.symm p (h.dN p θ v)] at hz
  linarith

theorem gradient_label : gradient I g (h.label θ v) p =
    -((h.b p θ)⁻¹^2 * h.db p θ v) • h.L p θ + (h.b p θ)⁻¹ • h.dN p θ v := by
  rw [gradient_split (t := t) (h.label θ v) p,h.grad_label]
  change -(mvfderiv I (h.label θ v) p (h.T p)) • h.T p + _ = _
  rw [h.T_label,L,smul_add,add_assoc]

theorem L_label : mvfderiv I (h.label θ v) p (h.L p θ) = 0 := by
  have hT : g p (h.dN p θ v) (h.T p) = 0 :=
    (h.metric.symm p _ _).trans ((time_perp_iff h.toTemporalSlab p _).mpr (h.dN_tangent p v))
  have hN : g p (h.dN p θ v) (h.N p θ) = 0 := (h.metric.symm p _ _).trans (h.N_dN p v)
  have hL : g p (h.dN p θ v) (h.L p θ) = 0 := by rw [L,map_add,hT,hN,add_zero]
  rw [← h.metric.toSmoothMetric.gradient_pairing,h.gradient_label,map_add,add_apply,map_smul,
    smul_apply,h.L_null,map_smul,smul_apply,hL,smul_zero,smul_zero,add_zero]

/-- Lemma `st:dispersive:null` (b), at every point including the faces. -/
theorem angular_identities :
    g p (h.N p θ) (h.dN p θ v) = 0 ∧
    mvfderiv I (h.label θ v) p (h.T p) = (h.b p θ)⁻¹^2 * h.db p θ v ∧
    sliceGradient I g t (h.label θ v) p =
      -((h.b p θ)⁻¹^2 * h.db p θ v) • h.N p θ + (h.b p θ)⁻¹ • h.dN p θ v ∧
    gradient I g (h.label θ v) p =
      -((h.b p θ)⁻¹^2 * h.db p θ v) • h.L p θ + (h.b p θ)⁻¹ • h.dN p θ v ∧
    mvfderiv I (h.label θ v) p (h.L p θ) = 0 :=
  ⟨h.N_dN p v,h.T_label p v,h.grad_label p v,h.gradient_label p v,h.L_label p v⟩

end Curvature.Dispersive.PhaseFamily
