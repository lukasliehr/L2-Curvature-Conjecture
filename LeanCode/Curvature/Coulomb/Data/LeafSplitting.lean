import Curvature.Coulomb.Data.NormalFermi

/-!
# Splitting of the spacetime connection on a leaf of a normal product

For a leaf `{r} × ℝ³` of `-n²dt² + g(t)` and spatial fields V the coordinates of the slab give
`D_Y V = ∇_Y V - k(Y,V)T` and `D_Y T = -k♯Y`, also at the time faces. The leaf need not be
maximal. This is used in `st:fd042-1:curvature-source` and `st:fd042-1:fermi-frame`.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X)
open Chart (christoffel IsMetricOn)
open Optical
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open CoordinateDensity (form metric_on)

local notation "I" => 𝓘(ℝ, X)

section Cartesian

variable {g : BilinearField I X}

theorem chartD_refl (a p : X) : chartD I a p = ContinuousLinearMap.id ℝ X := by
  rw [chartD,extChartAt_model_space_eq_id]
  exact mfderiv_id

theorem metric_representative (hg : IsRiemannian I g) (a p : X) :
    MetricRepresentative I g a p (form g) univ where
  source := by simp
  mem := mem_univ _
  metric := metric_on hg
  agrees := by
    rintro y -
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    have hy : extChartAt I a y = y := by rw [extChartAt_model_space_eq_id]; rfl
    conv_rhs => rw [← hy]
    have h := chartMetric_map I g (a := a) (p := y) (by simp) u v
    rw [chartD_refl] at h
    exact h.symm

theorem field_representative {V : X → X} (hV : ContDiff ℝ ∞ V) (a p : X) :
    VectorRepresentative I V a p V univ where
  isOpen := isOpen_univ
  mem := mem_univ _
  smooth := hV.contDiffOn
  agrees := by
    rintro y -
    have hy : extChartAt I a y = y := by rw [extChartAt_model_space_eq_id]; rfl
    have h := vectorEntry_apply («I» := I) (a := a) (p := y) (by simp) V
    rw [hy,chartD_refl] at h
    exact h.symm

/-- The Levi-Civita derivative in Cartesian coordinates. -/
theorem vectorDerivative_cartesian (hg : IsRiemannian I g) {V : X → X} (hV : ContDiff ℝ ∞ V)
    (x y : X) : hg.toSmoothMetric.vectorDerivative V x y =
      fderiv ℝ V x y + christoffel (form g) x y (V x) := by
  have h := hg.toSmoothMetric.vectorDerivative_eval (chartExtensions_of_smooth contMDiff_id)
    (fun p a _ => ⟨V,univ,field_representative hV a p⟩) (metric_representative hg x x)
    (field_representative hV x x) y
  have hy : extChartAt I x x = x := by rw [extChartAt_model_space_eq_id]; rfl
  rw [chartD_refl,hy] at h
  exact h

end Cartesian

namespace Leaf

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {J : Time.Domain} (P : SlabMetric J) (r : J) (x : X)

/-- The Levi-Civita derivative of the leaf at time r. -/
abbrev nabla (V : X → X) (x : X) : X →L[ℝ] X :=
  (riemannian P r).toSmoothMetric.vectorDerivative V x

/-- The endomorphism `k♯`. -/
def sharp : X →L[ℝ] X := (P.h (r.val,x)).inverse.comp (second P r x : X →L[ℝ] X →L[ℝ] ℝ)

theorem sharp_pair (u v : X) : P.h (r.val,x) (sharp P r x u) v = second P r x u v :=
  DFunLike.congr_fun ((metric_invertible P r x).self_apply_inverse (second P r x u)) v

theorem B_sharp : B P r x = P.n (r.val,x) • sharp P r x := rfl

/-- The Koszul formula for the leaf metric in the coordinates of the slab. -/
theorem nabla_pair {V : X → X} (hV : ContDiff ℝ ∞ V) (u w : X) :
    P.h (r.val,x) (nabla P r V x u) w = P.h (r.val,x) (fderiv ℝ V x u) w +
      (1/2:ℝ) * (P.dh (r.val,x) (0,u) (V x) w + P.dh (r.val,x) (0,V x) u w -
        P.dh (r.val,x) (0,w) u (V x)) := by
  have hd (v : X) : fderiv ℝ (form (metric P r)) x v = P.dh (r.val,x) (0,v) :=
    SlabMetric.space_derivative P.smooth_h (slab_mem P r x) v
  have h := (metric_on (riemannian P r)).christoffel_lower (mem_univ x) u (V x) w
  rw [hd,hd,hd] at h
  refine (congrArg (fun z : X => P.h (r.val,x) z w)
    (vectorDerivative_cartesian (riemannian P r) hV x u)).trans ?_
  simp only [map_add,_root_.add_apply]
  exact congrArg (P.h (r.val,x) (fderiv ℝ V x u) w + ·) h

/-- `D_Y V = ∇_Y V - k(Y,V) T` for a spatial field V, in the coordinates of the slab. -/
theorem cov_spatial {V : Event → X} (hV : Slab.Smooth J.carrier V) (u : X) :
    P.cov (fun q => (0,V q)) (r.val,x) (0,u) =
      (0,nabla P r (fun y => V (r.val,y)) x u) -
        second P r x u (V (r.val,x)) • P.T (r.val,x) := by
  have hp := slab_mem P r x
  have hn := (P.n_pos hp).ne'
  have hd : fderivWithin ℝ (fun q => ((0:ℝ),V q)) P.slab (r.val,x) (0,u) =
      (0,fderiv ℝ (fun y => V (r.val,y)) x u) := by
    have h := (hasFDerivWithinAt_const (0:ℝ) (r.val,x) P.slab).prodMk
      (SlabMetric.slab_differentiable hV hp).hasFDerivWithinAt
    refine (DFunLike.congr_fun (h.fderivWithin (P.unique _ hp)) _).trans (Prod.ext rfl ?_)
    exact (SlabMetric.space_derivative hV hp u).symm
  apply (P.metric_invertible hp).injective
  refine ContinuousLinearMap.ext fun w => ?_
  have hs : P.dh (r.val,x) w u (V (r.val,x)) = -(2 * P.n (r.val,x)) * w.1 *
      second P r x u (V (r.val,x)) + P.dh (r.val,x) (0,w.2) u (V (r.val,x)) := by
    have hw : w = w.1 • ((1:ℝ),(0:X)) + (0,w.2) := Prod.ext (by simp) (by simp)
    conv_lhs => rw [hw]
    rw [map_add,map_smul,second_eq,_root_.add_apply,_root_.add_apply,_root_.smul_apply,
      _root_.smul_apply,smul_eq_mul]
    field_simp
  rw [P.cov_apply,map_add,_root_.add_apply,hd,P.Γ_apply hp,map_sub,map_smul,_root_.sub_apply,
    _root_.smul_apply,P.T_pair hp,P.metric_apply,P.metric_apply,
    nabla_pair P r x (hV.spatial r.property),hs]
  simp only [mul_zero,zero_mul,zero_add,smul_eq_mul]
  ring

/-- `D_Y T = -k♯Y`, in the coordinates of the slab. -/
theorem cov_normal (u : X) : P.cov P.T (r.val,x) (0,u) = (0,-sharp P r x u) := by
  have hp := slab_mem P r x
  have hn := (P.n_pos hp).ne'
  apply (P.metric_invertible hp).injective
  refine ContinuousLinearMap.ext fun w => ?_
  have hT : P.dh (r.val,x) (P.T (r.val,x)) = (P.n (r.val,x))⁻¹ • P.dh (r.val,x) (1,0) := by
    rw [← map_smul]
    congr 1
    simp [SlabMetric.T]
  rw [P.cov_apply,map_add,_root_.add_apply,P.T_deriv hp,P.Γ_apply hp,P.metric_apply,
    P.metric_apply,hT,map_neg,_root_.neg_apply,sharp_pair,second_eq]
  simp only [SlabMetric.T,map_zero,_root_.zero_apply,_root_.smul_apply,smul_eq_mul]
  field_simp
  ring

/-- The inclusion of the tangent vectors of the leaf. -/
def push : TangentSpace I x →L[ℝ] TangentSpace A (slice r x) := mfderiv I A (slice r) x

theorem dι_push (u : X) : dι (slice r x) (push r x u) = (0,u) := slice_deriv r x u

theorem push_pair (u v : X) : P.field (slice r x) (push r x u) (push r x v) = metric P r x u v := by
  rw [← induced]
  rfl

theorem push_normal (u : X) : P.field (slice r x) (T P (slice r x)) (push r x u) = 0 := by
  rw [SlabMetric.field_apply,dι_push,P.normal_eq]
  exact (P.T_pair (slab_mem P r x) _).trans (by simp)

/-- `D_Y T = -k♯Y`. -/
theorem shape_push (u : X) : shape P (slice r x) (push r x u) = -push r x (sharp P r x u) := by
  apply (incl_invertible (slice r x)).injective
  rw [shape_coordinates,dι_push,map_neg,dι_push]
  exact (cov_normal P r x u).trans (Prod.ext neg_zero.symm rfl)

/-- The spatial field of the product with the given coefficients on every leaf. -/
def extend (V : X → X) (q : J × X) : TangentSpace A q := (dι q).inverse (0,V q.2)

theorem dι_extend (V : X → X) (q : J × X) : dι q (extend V q) = (0,V (incl q).2) :=
  (incl_invertible q).self_apply_inverse _

theorem extend_slice (V : X → X) : extend V (slice r x) = push r x (V x) :=
  (incl_invertible (slice r x)).injective ((dι_extend V _).trans (dι_push r x _).symm)

theorem const_slab {V : X → X} (hV : ContDiff ℝ ∞ V) :
    Slab.Smooth J.carrier fun p : Event => V p.2 := fun z _ => Slab.germ_iff.mpr
  ⟨univ,_,isOpen_univ,mem_univ z,(hV.comp contDiff_snd).contDiffOn,fun _ _ => rfl⟩

theorem spatial_slab {V : Event → X} (hV : Slab.Smooth J.carrier V) :
    Slab.Smooth J.carrier fun p : Event => ((0:ℝ),V p) := fun z hz =>
  (hV z hz).postcomp (a := fun v : X => ((0:ℝ),v)) hz isOpen_univ (mem_univ _)
    (contDiff_const.prodMk contDiff_id).contDiffOn

theorem extend_smooth {V : X → X} (hV : ContDiff ℝ ∞ V) :
    SmoothField A (extend (J := J) V) :=
  SlabMetric.smooth_field (spatial_slab (const_slab hV)) (dι_extend V)

/-- `D_Y V = ∇_Y V - k(Y,V) T` on a leaf. -/
theorem derivative_extend {V : X → X} (hV : ContDiff ℝ ∞ V) (u : X) :
    P.lorentzian.toSmoothMetric.vectorDerivative (extend V) (slice r x) (push r x u) =
      push r x (nabla P r V x u) - second P r x u (V x) • T P (slice r x) := by
  have hT : dι (slice r x) (T P (slice r x)) = P.T (r.val,x) := P.normal_eq (slice r x)
  apply (incl_invertible (slice r x)).injective
  rw [P.connection (spatial_slab (const_slab hV)) (dι_extend V),dι_push,map_sub,map_smul,dι_push,hT]
  exact cov_spatial P r x (const_slab hV) u

end Leaf
end Curvature.Coulomb
