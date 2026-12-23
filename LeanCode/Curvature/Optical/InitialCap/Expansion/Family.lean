import Curvature.Optical.InitialCap.Defects
import Curvature.Optical.InitialCap.Expansion.Operators
import Curvature.Optical.InitialCap.Expansion.Restrict
import Curvature.Optical.InitialCap.LowNorms

/-!
# Uniform families of cap sections

For step 1 of Lemma `st:fd096-3:expansion`. A family collects sections of slices, one round unit
vector for each, and bounds that are linear in the sizes. Every estimate for a family is uniform
in its members. The metric, the normal, the lapse and the tangent map of the graph are uniform
coefficients, and the ambient first derivatives have half order bounds on the sections.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (Mat form field)
open Sobolev (axis classicalGradient)
open DiagonalCaps (H1real)
open SelectedCartesian (dTheta)
open Sharp (X)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Sections of slices with the linear bounds used in step 1. -/
structure Family (ι : Type*) where
  η : ι → ℝ
  C : ι → Slice
  w : ι → Sphere
  v : ι → ℝ
  S : ∀ i, Section (C i).u (w i) (v i)
  e : ∀ i, planeAt (w i)
  K : ℝ
  one : 1 ≤ K
  nonneg : ∀ i, 0 ≤ η i
  small : ∀ i, K * η i ≤ 1/16
  unit : ∀ i, ‖e i‖ = 1
  regular : ∀ i x z, Dx (C i).u z x ≠ 0
  close : ∀ i x, ‖Dx (C i).u (w i) x - innerSL ℝ (w i).val‖ ≤ K * η i
  metric : ∀ i x, ‖(C i).g x - 1‖ ≤ K * η i
  dmetric : ∀ i j k l, H1real (fun x => fderiv ℝ (C i).g x (axis j) k l) ≤
    ENNReal.ofReal (K * η i)
  second : ∀ i j k, H1real (fun x => (C i).k x j k) ≤ ENNReal.ofReal (K * η i)
  lapse : ∀ i x, (C i).n x ∈ Icc (1/2:ℝ) 1
  dlapse : ∀ i, H1real (classicalGradient (C i).n) ≤ ENNReal.ofReal (K * η i)
  error : ∀ i x, ShellPointwise.errors ((C i).regular (regular i)) (w i) x ≤ K * η i
  dnormal : ∀ i, H1real (classicalGradient (((C i).regular (regular i)).N (w i))) ≤
    ENNReal.ofReal (K * η i)
  dtheta : ∀ i, H1real (dTheta ((C i).regular (regular i)) (w i)) ≤ ENNReal.ofReal (K * η i)
  trace : ∀ i, (S i).two ((C i).lapseLength (w i)) univ ≤ ENNReal.ofReal (K * η i)

namespace Family
variable {ι : Type*} (F : Family ι)

theorem r (i : ι) : Bounds.Regular (F.C i).g (F.C i).u := (F.C i).regular (F.regular i)

theorem K_nonneg : 0 ≤ F.K := zero_le_one.trans F.one

theorem size_le (i : ι) : F.η i ≤ 1/16 :=
  (le_mul_of_one_le_left (F.nonneg i) F.one).trans (F.small i)

theorem size_bound : ∃ T : ℝ, ∀ i, F.η i ≤ T := ⟨1/16,F.size_le⟩

/-- The points of the sections. -/
def Y (i : ι) (y : X) : Ambient := (F.S i).X y

theorem Y_smooth (i : ι) : ContDiff ℝ ∞ (F.Y i) := (F.S i).X_smooth

theorem slope (i : ι) (y : X) : ‖fderiv ℝ (F.S i).f y‖ ≤ 1/12 :=
  ((F.S i).slope_le (F.C i).seed ((F.small i).trans (by norm_num)) (F.close i) y).trans
    (by linarith [F.small i])

theorem tangent_bound (i : ι) (y : X) : ‖fderiv ℝ (F.Y i) y‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
  have h := (F.S i).X_fderiv y z
  change ‖fderiv ℝ (F.S i).X y z‖ ≤ _
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [Submodule.norm_coe,(F.S i).L.norm_map,norm_smul,norm_eq_of_mem_sphere,mul_one]
  have hf := ((fderiv ℝ (F.S i).f y).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (F.slope i y) (norm_nonneg z))
  linarith [norm_nonneg z]

/-! ## Restrictions of ambient first derivatives -/

theorem restrict {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {a : ι → Ambient → E} (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (h : ∀ i, H1real (a i) ≤ ENNReal.ofReal (F.K * F.η i)) :
    Half F.η (fun i y => a i (F.Y i y)) :=
  Half.restrict F.S (fun i y => (F.slope i y).trans (by norm_num)) ha F.nonneg F.K_nonneg h

theorem half_dg : Half F.η (fun i y => fderiv ℝ (F.C i).g (F.Y i y)) := by
  refine Half.operator fun j => Half.matrix fun k l => ?_
  refine F.restrict (a := fun i x => fderiv ℝ (F.C i).g x (axis j) k l) (fun i => ?_)
    fun i => F.dmetric i j k l
  exact (entryL k l).contDiff.comp
    (((F.C i).metric.smooth.fderiv_right (by simp)).clm_apply contDiff_const)

theorem half_dG : Half F.η (fun i y => fderiv ℝ (field (F.C i).g) (F.Y i y)) := by
  refine (F.half_dg.clm (ContinuousLinearMap.compL ℝ Ambient (Mat 3) (Chart.Form Ambient)
    (matrixForm 3))).congr fun i y => ?_
  exact ((matrixForm 3).hasFDerivAt.comp _
    ((F.C i).metric.smooth.differentiable (by simp) (F.Y i y)).hasFDerivAt).fderiv

theorem half_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {a : ι → Ambient → E} (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (h : ∀ i, H1real (classicalGradient (a i)) ≤ ENNReal.ofReal (F.K * F.η i)) :
    Half F.η (fun i y => fderiv ℝ (a i) (F.Y i y)) := by
  have hr := F.restrict (a := fun i => classicalGradient (a i))
    (fun i => (contDiff_piLp 2).mpr fun j =>
      ((ha i).fderiv_right (by simp)).clm_apply contDiff_const) h
  exact Half.operator fun j => (hr.clm (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => E) j)).congr
    fun _ _ => rfl

theorem half_dn : Half F.η (fun i y => fderiv ℝ (F.C i).n (F.Y i y)) :=
  F.half_gradient (fun i => (F.C i).lapse) F.dlapse

theorem normal_smooth (i : ι) : ContDiff ℝ ∞ ((F.C i).N (F.w i)) :=
  (SelectedCartesian.normal_smooth (F.r i) (F.w i)).neg

theorem half_dN : Half F.η (fun i y => fderiv ℝ ((F.C i).N (F.w i)) (F.Y i y)) := by
  refine (F.half_gradient (a := fun i => (F.r i).N (F.w i))
    (fun i => SelectedCartesian.normal_smooth (F.r i) (F.w i)) F.dnormal).neg.congr fun i y => ?_
  have he : (F.C i).N (F.w i) = -(F.r i).N (F.w i) := funext fun x => bridge_N _ (F.r i) _ x
  rw [he,fderiv_neg]

theorem half_k : Half F.η (fun i y => field (F.C i).k (F.Y i y)) := by
  have h : Half F.η (fun i y => (F.C i).k (F.Y i y)) := Half.matrix fun j k =>
    F.restrict (a := fun i x => (F.C i).k x j k)
      (fun i => (entryL j k).contDiff.comp (F.C i).second) fun i => F.second i j k
  exact h.clm (matrixForm 3)

/-! ## Coefficients -/

/-- A bounded ambient field with a half order derivative on the sections is a coefficient. -/
theorem coef_of_gradient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a : ι → Ambient → E} (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hb : ∃ B : ℝ, ∀ i x, ‖a i x‖ ≤ B) (h : Half F.η (fun i y => fderiv ℝ (a i) (F.Y i y))) :
    Coef (fun i y => a i (F.Y i y)) := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨A,hA,hL⟩ := h.lp F.nonneg
  refine ⟨fun i => (ha i).comp (F.Y_smooth i),max (max B 0) (2*(A*(1/16))),
    (le_max_right _ _).trans (le_max_left _ _),fun i => ⟨fun y =>
      ((hB i _).trans (le_max_left _ _)).trans (le_max_left _ _),?_⟩⟩
  have hd (y : X) : ‖fderiv ℝ (fun y => a i (F.Y i y)) y‖ ≤
      2 * ‖fderiv ℝ (a i) (F.Y i y)‖ := by
    have hc := ((ha i).differentiable (by simp) (F.Y i y)).hasFDerivAt.comp y
      ((F.Y_smooth i).differentiable (by simp) y).hasFDerivAt
    rw [show fderiv ℝ (fun y => a i (F.Y i y)) y = _ from hc.fderiv,mul_comm]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (F.tangent_bound i y) (norm_nonneg _))
  have hs := scaled (c := 2) (by norm_num) (hL i).1
  refine (eLpNorm_mono_real hd).trans (hs.trans (ENNReal.ofReal_le_ofReal ?_))
  refine le_trans ?_ (le_max_right _ _)
  have := mul_le_mul_of_nonneg_left (F.size_le i) hA
  linarith

theorem metric_near (i : ι) (x a b : Ambient) :
    |field (F.C i).g x a b - ⟪a,b⟫| ≤ 1/16 * ‖a‖ * ‖b‖ :=
  (form_near _ a b).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((F.metric i x).trans (F.small i)) (norm_nonneg _)) (norm_nonneg _))

theorem elliptic (i : ι) (x a : Ambient) :
    15/16 * ‖a‖^2 ≤ field (F.C i).g x a a ∧ field (F.C i).g x a a ≤ 17/16 * ‖a‖^2 := by
  have h := abs_le.mp (F.metric_near i x a a)
  rw [real_inner_self_eq_norm_sq] at h
  constructor <;> nlinarith [h.1,h.2]

theorem metric_bound (i : ι) (x : Ambient) : ‖field (F.C i).g x‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun a =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
  have h := abs_le.mp (F.metric_near i x a b)
  have hi := abs_le.mp (abs_real_inner_le_norm a b)
  have hp := mul_nonneg (norm_nonneg a) (norm_nonneg b)
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith [h.1,h.2,hi.1,hi.2]

theorem coef_G : Coef (fun i y => field (F.C i).g (F.Y i y)) :=
  F.coef_of_gradient (a := fun i => field (F.C i).g)
    (fun i => (matrixForm 3).contDiff.comp (F.C i).metric.smooth) ⟨2,F.metric_bound⟩ F.half_dG

theorem coef_R : Coef (fun i y => (field (F.C i).g (F.Y i y)).inverse) :=
  F.coef_G.inverse (c := 15/16) (by norm_num) fun i y a => (F.elliptic i _ a).1

theorem normal_near (i : ι) (x : Ambient) : ‖(F.C i).N (F.w i) x + (F.w i).val‖ ≤ F.K * F.η i := by
  rw [normal_defect _ (F.r i),norm_neg]
  exact (errors_split _ (F.r i) _ x (F.error i x)).2.2.1

theorem normal_bound (i : ι) (x : Ambient) : ‖(F.C i).N (F.w i) x‖ ≤ 2 := by
  have h := norm_sub_le ((F.C i).N (F.w i) x + (F.w i).val) (F.w i).val
  rw [add_sub_cancel_right,norm_eq_of_mem_sphere] at h
  linarith [F.normal_near i x,F.small i]

theorem coef_N : Coef (fun i y => (F.C i).N (F.w i) (F.Y i y)) :=
  F.coef_of_gradient F.normal_smooth ⟨2,F.normal_bound⟩ F.half_dN

theorem coef_n : Coef (fun i y => (F.C i).n (F.Y i y)) :=
  F.coef_of_gradient (fun i => (F.C i).lapse) ⟨1,fun i x => by
    rw [Real.norm_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans (F.lapse i x).1)]
    exact (F.lapse i x).2⟩ F.half_dn

theorem coef_ninv : Coef (fun i y => ((F.C i).n (F.Y i y))⁻¹) :=
  F.coef_n.inv (c := 1/2) (by norm_num) fun i y =>
    (F.lapse i _).1.trans (le_abs_self _)

/-- The covector `g(N,·)`. -/
theorem coef_flat : Coef (fun i y => field (F.C i).g (F.Y i y) ((F.C i).N (F.w i) (F.Y i y))) :=
  F.coef_G.apply F.coef_N

/-! ## The tangent map of the graph -/

/-- The component of `g(N,·)` on the direction. -/
def lead (i : ι) (y : X) : ℝ :=
  field (F.C i).g (F.Y i y) ((F.C i).N (F.w i) (F.Y i y)) (F.w i).val

theorem const_w : Coef (fun i (_ : X) => (F.w i).val) :=
  Coef.const ⟨1,fun i => (norm_eq_of_mem_sphere (F.w i)).le⟩

theorem coef_lead : Coef F.lead := F.coef_flat.apply F.const_w

theorem lead_le (i : ι) (y : X) : F.lead i y ≤ -1/2 := by
  have h := abs_le.mp (F.metric_near i (F.Y i y) ((F.C i).N (F.w i) (F.Y i y)) (F.w i).val)
  have hn := F.normal_bound i (F.Y i y)
  have hi : ⟪(F.C i).N (F.w i) (F.Y i y),(F.w i).val⟫ ≤ -1 + 1/16 := by
    have he : ⟪(F.C i).N (F.w i) (F.Y i y),(F.w i).val⟫ =
        ⟪(F.C i).N (F.w i) (F.Y i y) + (F.w i).val,(F.w i).val⟫ - 1 := by
      rw [inner_add_left,sphere_inner,add_sub_cancel_right]
    have hb := (le_abs_self _).trans
      (abs_real_inner_le_norm ((F.C i).N (F.w i) (F.Y i y) + (F.w i).val) (F.w i).val)
    rw [norm_eq_of_mem_sphere,mul_one] at hb
    rw [he]
    linarith [F.normal_near i (F.Y i y),F.small i]
  rw [norm_eq_of_mem_sphere,mul_one] at h
  unfold lead
  linarith [h.2]

/-- The horizontal axes of the sections. -/
def flat (i : ι) : X →L[ℝ] Ambient :=
  (planeAt (F.w i)).subtypeL.comp (F.S i).L.toContinuousLinearEquiv.toContinuousLinearMap

theorem flat_apply (i : ι) (z : X) : F.flat i z = ((F.S i).L z).val := rfl

theorem const_flat : Coef (fun i (_ : X) => F.flat i) :=
  Coef.const ⟨1,fun i => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [flat_apply,Submodule.norm_coe,(F.S i).L.norm_map,one_mul]⟩

/-- The differential of the phase in terms of the normal covector. -/
theorem flat_eq (i : ι) (x z : Ambient) : field (F.C i).g x ((F.C i).N (F.w i) x) z =
    -((F.C i).b (F.w i) x * Dx (F.C i).u (F.w i) x z) := by
  have h := ((F.r i).phase (F.w i)).du (mem_univ x) z
  have hb := ((F.r i).phase (F.w i)).a_pos (mem_univ x)
  have hd : Dx (F.C i).u (F.w i) x z = fderiv ℝ ((F.r i).phase (F.w i)).u x z := rfl
  rw [hd,h,bridge_b _ (F.r i),bridge_N _ (F.r i),map_neg,_root_.neg_apply]
  change _ = -(((F.r i).phase (F.w i)).a x * _)
  rw [mul_inv_cancel_left₀ hb.ne']
  rfl

theorem height_eq (i : ι) (y : X) : fderiv ℝ (F.S i).f y =
    -((F.lead i y)⁻¹ • (field (F.C i).g (F.Y i y) ((F.C i).N (F.w i) (F.Y i y))).comp
      (F.flat i)) := by
  ext1 z
  have hl := F.lead_le i y
  have hs := (F.S i).slope_identity (F.C i).seed y z
  have h₁ := F.flat_eq i (F.Y i y) ((F.S i).L z).val
  have h₂ : F.lead i y = _ := F.flat_eq i (F.Y i y) (F.w i).val
  have he : field (F.C i).g (F.Y i y) ((F.C i).N (F.w i) (F.Y i y)) ((F.S i).L z).val =
      -(fderiv ℝ (F.S i).f y z * F.lead i y) := by
    rw [h₁,h₂]
    change Dx (F.C i).u (F.w i) (F.Y i y) _ + _ * Dx (F.C i).u (F.w i) (F.Y i y) _ = 0 at hs
    linear_combination (-(F.C i).b (F.w i) (F.Y i y)) * hs
  change _ = -((F.lead i y)⁻¹ * field (F.C i).g (F.Y i y) ((F.C i).N (F.w i) (F.Y i y))
    ((F.S i).L z).val)
  rw [he]
  have hn : F.lead i y ≠ 0 := by linarith
  field_simp

theorem coef_height : Coef (fun i y => fderiv ℝ (F.S i).f y) := by
  have h := (F.coef_lead.inv (c := 1/2) (by norm_num) fun i y => by
    rw [abs_of_nonpos (by linarith [F.lead_le i y])]
    linarith [F.lead_le i y]).smul (F.coef_flat.comp_op F.const_flat)
  exact h.neg.congr F.height_eq

theorem tangent_eq (i : ι) (y : X) : fderiv ℝ (F.Y i) y =
    F.flat i + (fderiv ℝ (F.S i).f y).smulRight (F.w i).val :=
  ContinuousLinearMap.ext fun z => (F.S i).X_fderiv y z

/-- The tangent map of the graph is a coefficient. -/
theorem coef_T : Coef (fun i y => fderiv ℝ (F.Y i) y) :=
  (F.const_flat.add (F.coef_height.rank F.const_w)).congr F.tangent_eq

/-- Derivatives along the sections of a bounded ambient field with a half order derivative. -/
theorem tame_of_gradient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a : ι → Ambient → E} (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hb : ∃ B : ℝ, ∀ i x, ‖a i x‖ ≤ B) (h : Half F.η (fun i y => fderiv ℝ (a i) (F.Y i y))) :
    Tame F.η (fun i y => a i (F.Y i y)) :=
  ⟨F.coef_of_gradient ha hb h,(h.comp_op' F.coef_T).congr fun i y =>
    (((ha i).differentiable (by simp) (F.Y i y)).hasFDerivAt.comp y
      ((F.Y_smooth i).differentiable (by simp) y).hasFDerivAt).fderiv⟩

end Family
end Curvature.Optical.InitialCap
