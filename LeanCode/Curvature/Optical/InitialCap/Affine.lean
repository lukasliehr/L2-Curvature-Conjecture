import Curvature.Initial.PhysicalSeed.Flat
import Curvature.Initial.SelectedPerturbation.Flat
import Curvature.Initial.SmoothProfile.Components
import Curvature.Einstein.EuclideanNorms.Basic
import Curvature.Optical.InitialCap.Fields

/-!
# The affine cap at size zero

Lemma `st:gp2-s147-cap:affine`. The low norms of both pairs vanish, so
the pairs are Euclidean and the glued seed is the scalar product. The
round Hessian of the inclusion gives the second angular derivative of
the normals.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane point form_one)
open RicciCoordinates (Mat form field)
open Sobolev (axis)
open Inversion (Seed flat)
open Annulus (CutoffInput Parameters)
open PreparedInitial.Seed (Choices)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {S : Extension.Classical.Setup c} {p : Parameters S}

/-! ## The pairs and the seed -/

/-- At size zero both normalized pairs are Euclidean. -/
theorem affine_pairs (P : Choices p) (D : CutoffInput p) (hz : D.d.η.toReal = 0) :
    D.h = (fun _ => 1) ∧ D.l = (fun _ => 0) ∧ D.g = (fun _ => 1) ∧ D.k = (fun _ => 0) := by
  obtain ⟨hh,hg,hk⟩ := PhysicalSeed.zero_data (P.strip.normalized D) hz
  refine ⟨hh,?_,hg,hk⟩
  have h : Cap.integer volume 1 D.l ≤ 0 := by
    have h := Cap.low_bound D
    rw [hz,mul_zero,ENNReal.ofReal_zero] at h
    exact le_add_self.trans h
  rw [Cap.integer_global D.physical_smooth.2] at h
  have h₀ := (Weighted.value_le_unweightedNorm ⊤ 1 D.l).trans h
  rw [Weighted.vol_top] at h₀
  have hc := D.physical_smooth.2.continuous
  have he := (eLpNorm_eq_zero_iff hc.aestronglyMeasurable (by norm_num)).mp (le_antisymm h₀ zero_le)
  exact Measure.eq_of_ae_eq he hc continuous_const

/-- Both signed seeds are the scalar product. -/
theorem affine_seeds (P : Choices p) (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold)
    (B : StripSelection.Frame) (hz : D.d.η.toReal = 0) (x : Ambient) (w : Sphere) :
    P.U D hs B (x,w) = ⟪x,w.val⟫ ∧ -P.U D hs B (x,-w) = ⟪x,w.val⟫ := by
  rw [(P.affine D hs B hz).2]
  refine ⟨rfl,?_⟩
  change -⟪x,-w.val⟫ = _
  rw [inner_neg_right,neg_neg]

/-! ## Sections of the scalar product -/

/-- The differential of the scalar product. -/
theorem flat_Dx (w : Sphere) (x : Ambient) : Dx flat w x = innerSL ℝ w.val := by
  have h := (innerSL ℝ w.val).hasFDerivAt (x := x)
  rw [show ⇑(innerSL ℝ w.val) = fun y => flat (y,w) from
    funext fun y => (real_inner_comm y w.val)] at h
  exact h.fderiv

theorem flat_regular (w : Sphere) (x : Ambient) : Dx flat w x ≠ 0 := by
  intro he
  have h := DFunLike.congr_fun ((flat_Dx w x).symm.trans he) w.val
  change ⟪w.val,w.val⟫ = 0 at h
  rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere] at h
  norm_num at h

section Plane
variable (w : Sphere) (v : ℝ)

/-- The affine section is the translated orthogonal plane, and the
orthogonal projection inverts the translation. -/
theorem affine_plane : {x : Ambient | ⟪x,w.val⟫ = v} =
      range (fun y : planeAt w => v • w.val + y.val) ∧
    (∀ y : planeAt w, CapArea.project w (v • w.val + y.val) = y) ∧
    ∀ x : Ambient, ⟪x,w.val⟫ = v → v • w.val + (CapArea.project w x).val = x := by
  have hw : ⟪w.val,w.val⟫ = 1 := by rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow]
  have ho (y : planeAt w) : ⟪w.val,y.val⟫ = 0 := by
    rw [← Submodule.mem_orthogonal_singleton_iff_inner_right,← Angular.planeAt_eq]
    exact y.property
  have hr (x : Ambient) (hx : ⟪x,w.val⟫ = v) : v • w.val + (CapArea.project w x).val = x := by
    rw [Coercivity.project_apply,real_inner_comm,hx,add_sub_cancel]
  refine ⟨Subset.antisymm (fun x hx => ⟨_,hr x hx⟩) ?_,fun y => ?_,hr⟩
  · rintro _ ⟨y,rfl⟩
    change ⟪v • w.val + y.val,w.val⟫ = v
    rw [inner_add_left,real_inner_smul_left,hw,real_inner_comm,ho,mul_one,add_zero]
  · apply Subtype.ext
    rw [Coercivity.project_apply,inner_add_right,real_inner_smul_right,hw,ho,mul_one,add_zero,
      add_sub_cancel_left]

/-- Every ordered orthonormal basis gives the affine graph. -/
def affineSection {Q : Mat 3} (hQ : Qᵀ * Q = 1) (hw : euclideanOperator Q (axis 2) = w.val) :
    Section flat w v where
  Q := Q
  orthogonal := hQ
  vertical := hw
  f _ := v
  smooth := contDiff_const
  level := by
    ext x
    rw [EntireGraph.mem_graph hQ]
    have h := Local.height_axis hQ hw (EntireGraph.foot Q x) (EntireGraph.height Q x)
    rw [EntireGraph.project hQ] at h
    rw [← h]
    rfl
  regular x _ := flat_regular w x

variable {Q : Mat 3} (hQ : Qᵀ * Q = 1) (hw : euclideanOperator Q (axis 2) = w.val)

theorem affine_tangent (y z : Plane) :
    fderiv ℝ (affineSection w v hQ hw).X y z = ((affineSection w v hQ hw).L z).val := by
  let T := affineSection w v hQ hw
  let R : Plane →L[ℝ] Ambient :=
    (planeAt w).subtypeL.comp T.L.toContinuousLinearEquiv.toContinuousLinearMap
  have h : HasFDerivAt T.X R y := by
    rw [show T.X = fun y => R y + v • w.val from funext T.X_eq]
    exact R.hasFDerivAt.add_const _
  rw [h.fderiv]
  rfl

/-- The induced metric is the identity matrix, with density one. -/
theorem affine_metric (y : Plane) :
    (affineSection w v hQ hw).gamma (fun _ => 1) y = 1 ∧
    (affineSection w v hQ hw).J (fun _ => 1) y = 1 := by
  have h : (affineSection w v hQ hw).gamma (fun _ => 1) y = 1 := by
    ext i j
    rw [Section.gamma_apply,form_one,Section.Z,Section.Z,affine_tangent,affine_tangent,
      ← Submodule.coe_inner,LinearIsometryEquiv.inner_map_map]
    fin_cases i <;> fin_cases j <;> simp [axis,EuclideanSpace.inner_single_left]
  exact ⟨h,by rw [Section.J,h,Matrix.det_one,Real.sqrt_one]⟩

/-- The area of the affine section is Euclidean area on the plane. -/
theorem affine_area : (affineSection w v hQ hw).area (fun _ => 1) =
    (volume : Measure (planeAt w)).map (fun y => v • w.val + y.val) := by
  let T := affineSection w v hQ hw
  have hc : EntireGraph.chartArea Q (fun _ => 1) (fun _ : Plane => v) = volume := by
    have he (y : Plane) : EntireGraph.rho Q (fun _ => 1) (fun _ => v) y = 1 :=
      (affine_metric w v hQ hw y).2
    simp_rw [EntireGraph.chartArea,he,ENNReal.ofReal_one]
    exact withDensity_one
  change Measure.map (EntireGraph.F Q fun _ => v) (EntireGraph.chartArea Q (fun _ => 1)
    fun _ => v) = _
  have hm : Continuous (fun y : planeAt w => v • w.val + y.val) := by fun_prop
  rw [hc,← T.L.measurePreserving.map_eq,
    Measure.map_map hm.measurable T.L.continuous.measurable]
  exact congrArg (fun F : Plane → Ambient => volume.map F)
    (funext fun y => (T.X_eq y).trans (add_comm _ _))

end Plane

/-! ## The foliations of the scalar product -/

theorem unit_length (v : Ambient) : Continuity.length 1 v = ‖v‖ := by
  rw [Continuity.length,form_one,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

section Metric
variable (M : Double.Metric) (hM : M.g = fun _ => 1) (w : Sphere) (x : Ambient) (hx : x ∈ M.Ω)
include hM

theorem flat_dot (v z : Ambient) : M.dot x v z = ⟪v,z⟫ := by
  change form (M.g x) v z = _
  rw [hM,form_one]

include hx in
theorem flat_gradient : M.grad (fun y => flat (y,w)) x = w.val := by
  apply ext_inner_right ℝ
  intro v
  rw [← flat_dot M hM x,M.gradient_pair hx]
  exact DFunLike.congr_fun (flat_Dx w x) v

include hx in
theorem flat_lapse : (M.length x (M.grad (fun y => flat (y,w)) x))⁻¹ = 1 := by
  rw [flat_gradient M hM w x hx,Double.Metric.length,hM,unit_length,norm_eq_of_mem_sphere,inv_one]

end Metric

/-- Second round derivative of the inclusion, with its Cartesian target. -/
theorem inclusion_hessian (w : Sphere) (v e : planeAt w) :
    AngularChain.H (fun z : Sphere => z.val) w v e = -(⟪v,e⟫ • w.val) := by
  have hs : ContMDiffAt (𝓡 2) 𝓘(ℝ,Ambient) ∞ (fun z : Sphere => z.val) w :=
    contMDiff_coe_sphere w
  have hc (a b : planeAt w) (i : Fin 3) :
      AngularChain.H (fun z : Sphere => z.val) w a b i =
        AngularChain.H (fun z : Sphere => z.val i) w a b :=
    SmoothProfile.proj_second (EuclideanSpace.proj (𝕜 := ℝ) i) (AngularChain.extension hs) _ _ _
  have hu (a b : planeAt w) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
      AngularChain.H (fun z : Sphere => z.val) w a b = -(⟪a,b⟫ • w.val) := by
    ext i
    rw [hc,SelectedPerturbation.hessian a b ha hb]
    simp [mul_comm]
  have hm (r t : ℝ) (a b : planeAt w) : AngularChain.H (fun z : Sphere => z.val) w (r • a) (t • b) =
      (r*t) • AngularChain.H (fun z : Sphere => z.val) w a b := by
    simp only [AngularChain.H,Submodule.coe_smul,map_smul,_root_.smul_apply,smul_sub,smul_smul,
      mul_comm t]
  by_cases hv : v = 0
  · have h := hm 0 1 v e
    rw [zero_smul,one_smul,zero_mul,zero_smul] at h
    rw [hv,h,inner_zero_left,zero_smul,neg_zero]
  by_cases he : e = 0
  · have h := hm 1 0 v e
    rw [zero_smul,one_smul,mul_zero,zero_smul] at h
    rw [he,h,inner_zero_right,zero_smul,neg_zero]
  have hv' := norm_ne_zero_iff.mpr hv
  have he' := norm_ne_zero_iff.mpr he
  have h := hm ‖v‖ ‖e‖ (‖v‖⁻¹ • v) (‖e‖⁻¹ • e)
  rw [smul_smul,smul_smul,mul_inv_cancel₀ hv',mul_inv_cancel₀ he',one_smul,one_smul,
    hu (‖v‖⁻¹ • v) (‖e‖⁻¹ • e) (by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hv'])
      (by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ he']),real_inner_smul_left,
    real_inner_smul_right] at h
  rw [h,smul_neg,smul_smul]
  congr 2
  field_simp

/-- The slice of a cap at size zero. -/
structure Slice.Affine (C : Slice) : Prop where
  g : C.g = fun _ => 1
  k : C.k = fun _ => 0
  h : C.h = fun _ => 1
  l : C.l = fun _ => 0
  u : C.u = flat

theorem slice_affine (P : Choices p) (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold)
    (B : StripSelection.Frame) (hz : D.d.η.toReal = 0) {n : Ambient → ℝ} (hn : ContDiff ℝ ∞ n)
    (hp : ∀ x, 0 < n x) : (slice P D hs B hn hp).Affine :=
  have h := affine_pairs P D hz
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,(P.affine D hs B hz).2⟩

namespace Slice.Affine
variable {C : Slice} (h : C.Affine) (w : Sphere) (x : Ambient)
include h

theorem covector : Dx C.u w x = innerSL ℝ w.val ∧ x ∈ C.domain w := by
  rw [Slice.domain,mem_setOf_eq,h.u]
  exact ⟨flat_Dx w x,flat_regular w x⟩

theorem lapses : C.b w x = 1 ∧ C.a w x = 1 := by
  have hx := (h.covector w x).2
  have hu : C.phase w = fun y => flat (y,w) := by
    funext y
    rw [Slice.phase,h.u]
  rw [Slice.b,Slice.a,hu]
  exact ⟨flat_lapse (C.phys w) h.g w x hx,flat_lapse (C.aux w) h.h w x hx⟩

/-- The normal in the direction of decreasing phase, in both pairs. -/
theorem normals : C.N w x = -w.val ∧ -C.Na w x = -w.val := by
  have hx := (h.covector w x).2
  have hu : C.phase w = fun y => flat (y,w) := by
    funext y
    rw [Slice.phase,h.u]
  rw [Slice.N,Slice.Na,(h.lapses w x).1,(h.lapses w x).2,one_smul,one_smul,hu,
    flat_gradient (C.phys w) h.g w x hx,flat_gradient (C.aux w) h.h w x hx]
  exact ⟨rfl,rfl⟩

/-- Both orthogonal projections are the Euclidean one. -/
theorem projections (v : Ambient) : C.proj w x v = v - ⟪w.val,v⟫ • w.val ∧
    C.auxProj w x v = v - ⟪w.val,v⟫ • w.val := by
  have h₁ := (h.normals w x).1
  have h₂ := neg_injective (h.normals w x).2
  constructor
  · change v - (C.phys w).dot x (C.N w x) v • C.N w x = _
    rw [flat_dot (C.phys w) h.g,h₁,inner_neg_left,smul_neg,neg_smul,neg_neg]
  · change v - (C.aux w).dot x (C.Na w x) v • C.Na w x = _
    rw [flat_dot (C.aux w) h.h,h₂]

/-- First and second round derivatives of both normals. -/
theorem angular_normals (e f : planeAt w) :
    delta C.N w x e = -e.val ∧ delta (fun z y => -C.Na z y) w x e = -e.val ∧
    AngularChain.H (fun z => C.N z x) w e f = ⟪e,f⟫ • w.val ∧
    AngularChain.H (fun z => -C.Na z x) w e f = ⟪e,f⟫ • w.val := by
  have h₁ : (fun z => C.N z x) = fun z => -z.val := funext fun z => (h.normals z x).1
  have h₂ : (fun z => -C.Na z x) = fun z => -z.val := funext fun z => (h.normals z x).2
  have hs : ContMDiffAt (𝓡 2) 𝓘(ℝ,Ambient) ∞ (fun z : Sphere => z.val) w :=
    contMDiff_coe_sphere w
  have hd : AngularChain.d (fun z : Sphere => -z.val) w e = -e.val := by
    rw [← SmoothProfile.angular_id w e]
    have h := SmoothProfile.proj_angular (-ContinuousLinearMap.id ℝ Ambient) hs e
    exact h.symm
  have hH : AngularChain.H (fun z : Sphere => -z.val) w e f = ⟪e,f⟫ • w.val := by
    have h := SmoothProfile.proj_second (-ContinuousLinearMap.id ℝ Ambient)
      (AngularChain.extension hs) e.val f.val (Coercivity.symbol w.val e.val f.val)
    refine h.symm.trans ?_
    have hi := inclusion_hessian w e f
    rw [AngularChain.H] at hi
    rw [hi]
    exact neg_neg _
  rw [delta,delta,h₁,h₂]
  exact ⟨hd,hd,hH,hH⟩

/-- The tangential part of the round Hessian and the metric defect vanish. -/
theorem defects (e f : planeAt w) :
    C.proj w x (AngularChain.H (fun z => C.N z x) w e f) = 0 ∧
    C.auxProj w x (AngularChain.H (fun z => -C.Na z x) w e f) = 0 ∧
    form (C.g x) (delta C.N w x e) (delta C.N w x f) - ⟪e,f⟫ = 0 ∧
    form (C.h x) (delta (fun z y => -C.Na z y) w x e)
      (delta (fun z y => -C.Na z y) w x f) - ⟪e,f⟫ = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.angular_normals w x e f
  obtain ⟨h₁',h₂',_⟩ := h.angular_normals w x f f
  have hw : ⟪w.val,w.val⟫ = 1 := by rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow]
  have hp (r : ℝ) : r • w.val - ⟪w.val,r • w.val⟫ • w.val = 0 := by
    rw [real_inner_smul_right,hw,mul_one,sub_self]
  rw [h₃,h₄,h₁,h₂,h₁',h₂',(h.projections w x _).1,(h.projections w x _).2,h.g,h.h,form_one,
    inner_neg_neg,hp]
  exact ⟨rfl,rfl,sub_self _,sub_self _⟩

/-- The physical star lapse. -/
theorem star_lapse : (⟪w.val,euclideanOperator (C.g x)⁻¹ w.val⟫) ^ (-(1/2) : ℝ) = 1 := by
  rw [h.g,inv_one,euclideanOperator_one,real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere,one_pow,Real.one_rpow]

/-- All angular derivatives of the three lapses vanish, also after a spatial derivative. -/
theorem lapse_derivatives {F : Sphere → Ambient → ℝ}
    (hF : F = C.b ∨ F = C.a ∨
      F = fun z y => (⟪z.val,euclideanOperator (C.g y)⁻¹ z.val⟫) ^ (-(1/2) : ℝ))
    (e f : planeAt w) :
    delta F w x e = 0 ∧ AngularChain.H (fun z => F z x) w e f = 0 ∧
    fderiv ℝ (fun y => delta F w y e) x = 0 := by
  have he : F = fun _ _ => 1 := by
    rcases hF with rfl|rfl|rfl
    · exact funext fun z => funext fun y => (h.lapses z y).1
    · exact funext fun z => funext fun y => (h.lapses z y).2
    · exact funext fun z => funext fun y => h.star_lapse z y
  have hd (y : Ambient) : delta F w y e = 0 := by
    rw [he,delta,AngularChain.d]
    change fderiv ℝ (fun _ : Ambient => (1:ℝ)) w.val e.val = 0
    rw [fderiv_const_apply,_root_.zero_apply]
  refine ⟨hd x,?_,?_⟩
  · rw [he,AngularChain.H]
    change fderiv ℝ (fderiv ℝ (fun _ : Ambient => (1:ℝ))) w.val e.val f.val -
      fderiv ℝ (fun _ : Ambient => (1:ℝ)) w.val _ = 0
    simp
  · simp_rw [hd]
    exact fderiv_const_apply _

/-- Differences of the physical normals have the Euclidean length of the angles. -/
theorem normal_difference (ν : Sphere) :
    Continuity.length (C.g x) (C.N w x - C.N ν x) = ‖w.val - ν.val‖ := by
  rw [h.g,unit_length,(h.normals w x).1,(h.normals ν x).1,neg_sub_neg,norm_sub_rev]

end Slice.Affine
end Curvature.Optical.InitialCap
