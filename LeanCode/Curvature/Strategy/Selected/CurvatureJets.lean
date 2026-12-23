import Curvature.Exterior.Coefficients
import Curvature.Exterior.Curvature.Frame
import Curvature.Exterior.ProductFields
import Curvature.Optical.AngularGeometry.CurvatureFields
import Curvature.Optical.PhaseSlab.Norms
import Curvature.Optical.PhaseSlab.SecondForm
import Curvature.ReferenceLapse.NormalEquation.Gauss

/-!
# Curvature lengths of a normal slab in Cartesian coordinates

For `st:fd152-4:reference-exterior`. At every point of a closed normal slab on `[0,S] × ℝ³` the
curvature and its covariant derivative are the first two curvature jets of any smooth normal
extension of the metric in four Cartesian coordinates. Their observer lengths are those of the
exterior coefficient estimates.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option maxRecDepth 4096

namespace Curvature.Strategy.Selected

open Chart (MetricPullbackOn)
open Einstein (point spacetime)
open Einstein.BottomConstraints (NormalExtension ambient mem_domain)
open Harmonic (X)
open Optical.AngularGeometry (NormalSlab)
open Optical.AngularGeometry.NormalSlab
open Optical.PhaseSlab (size size_nonneg size_sq observer)
open Optical.Slab (side)
open ReferenceLapse.NormalEquation (Extends exists_extension)

section Extension

variable {J : Time.Domain} {D : NormalSlab J X X} {W : Set (ℝ × X)} {n : ℝ × X → ℝ}
    {h : ℝ × X → Chart.Form X} {g : ℝ × X → Chart.Form (ℝ × X)}
    (e : Extends D (chartAt X (0:X)) W n h g) {z : ℝ × X} (hz : z ∈ side J.carrier X ∩ W)
include e hz

/-- The curvature of the slab is the curvature of an extension of its metric. -/
theorem riem_extension : D.riem z = Chart.curvature g z := by
  refine ContinuousMultilinearMap.ext fun v => ?_
  have h := e.curvature hz (v 0) (v 1) (v 2) (v 3)
  rw [metricIn_space] at h
  exact h.symm

/-- The covariant derivative of the curvature is the first curvature jet of an extension. -/
theorem covT_extension (w : ℝ × X) (v : Fin 4 → ℝ × X) :
    D.covT z D.riem w v = Chart.curvatureJet g 1 z (Fin.cons (α := fun _ => ℝ × X) w v) := by
  have hT : EqOn (Chart.curvature g) (repT (chartAt X (0:X)) D.riem) (side J.carrier X ∩ W) :=
    fun y hy => by
      refine (riem_extension e hy).symm.trans (ContinuousMultilinearMap.ext fun w => ?_)
      have hf := repT_apply (χ := chartAt X (0:X)) (p := y) (chart_mem_maximalAtlas (0:X))
        (mem_univ _) D.riem w
      simp only [frame_space] at hf
      exact hf.symm
  have h₁ := e.within hT e.block.ambient.smooth_curvature hz
  change D.covTIn (chartAt X (0:X)) (repT (chartAt X (0:X)) D.riem) z w v =
    Chart.covDeriv (Chart.christoffel g) (Chart.curvature g) z (Fin.cons (α := fun _ => ℝ × X) w v)
  rw [covTIn,h₁,e.connection hz,← hT hz]
  rfl

end Extension

variable {S : ℝ} {pos : 0 < S} (D : NormalSlab (Time.Domain.closedInterval pos) X X) (e : ℕ → ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 S) {x : X}
include ht

/-- The curvature jets of orders zero and one of any normal extension in four coordinates. -/
theorem curvature_cartesian (A : NormalExtension S univ (D.cartesian e).n (D.cartesian e).g)
    (hA : point t x ∈ A.V) :
    (∀ v, D.riem (t,x) v =
      Chart.curvatureJet (ambient A.N A.G) 0 (point t x) fun i => spacetime (v i)) ∧
    ∀ (w : ℝ × X) (v : Fin 4 → ℝ × X), D.covT (t,x) D.riem w v =
      Chart.curvatureJet (ambient A.N A.G) 1 (point t x)
        fun i => spacetime (Fin.cons (α := fun _ => ℝ × X) w v i) := by
  obtain ⟨W,n,h,g,hW,E⟩ := exists_extension D (chart_mem_maximalAtlas (0:X)) (z := (t,x))
    ⟨ht,mem_univ _⟩
  let U : Set (ℝ × X) := W ∩ spacetime ⁻¹' A.V
  have hU : IsOpen U := E.block.isOpen.inter (A.openSet.preimage spacetime.continuous)
  have P : MetricPullbackOn spacetime g (ambient A.N A.G) (side (Icc 0 S) X ∩ U) U A.V := by
    refine ⟨E.block.ambient.mono hU inter_subset_left,A.metric,spacetime.contDiff.contDiffOn,
      (side_unique (Time.Domain.closedInterval pos) X).inter hU,inter_subset_right,
      fun y hy => hy.2.2,spacetime.toLinearEquiv.finrank_eq,fun y hy u v => ?_⟩
    have hd : spacetime y ∈ Einstein.BottomConstraints.domain S univ ∩ A.V :=
      ⟨(mem_domain (t := y.1) (x := y.2)).mpr ⟨hy.1.1,mem_univ _⟩,hy.2.2⟩
    rw [spacetime.fderiv,A.agree hd,E.metric ⟨hy.1,hy.2.1⟩,metricIn_space]
    exact D.cartesian_metric e hy.1.1 u v
  have hz : (t,x) ∈ side (Icc 0 S) X ∩ U := ⟨⟨ht,mem_univ _⟩,hW,hA⟩
  refine ⟨fun v => ?_,fun w v => ?_⟩
  · have h := P.curvatureJet_map 0 hz v
    simp only [spacetime.fderiv] at h
    exact (DFunLike.congr_fun (riem_extension E ⟨hz.1,hW⟩) v).trans h
  · have h := P.curvatureJet_map 1 hz (Fin.cons (α := fun _ => ℝ × X) w v)
    simp only [spacetime.fderiv,ContinuousLinearEquiv.coe_coe] at h
    rw [show spacetime (t,x) = point t x from rfl] at h
    rw [covT_extension E ⟨hz.1,hW⟩ w v]
    convert h using 1

/-- The observer length on the slab is the observer length of the Cartesian fields. -/
theorem size_cartesian {p : Exterior.Parameters} {η : ℝ}
    (hd : Exterior.Input p η (D.cartesian e)) {r : ℕ} (F : (ℝ × X) [×r]→L[ℝ] ℝ)
    (u : (Fin r → Einstein.X) → ℝ) (h : ∀ v, F v = u fun i => spacetime (v i)) :
    size D (t,x) F = (D.cartesian e).observerLength (point t x) u := by
  obtain ⟨b,hb,-,ho⟩ := Exterior.CurvatureModel.physical_frame hd
    (mem_domain.mpr ⟨ht,mem_univ x⟩)
  have hm (u v : ℝ × X) : D.metric (t,x) u v =
      (D.cartesian e).spacetime (point t x) (spacetime u) (spacetime v) :=
    D.cartesian_metric e (z := (t,x)) ht u v
  have hT : spacetime (D.T (t,x)) = (D.cartesian e).T (point t x) := by
    change spacetime ((D.n (t,x))⁻¹,(0:X)) = (D.n (spacetime.symm (spacetime (t,x))))⁻¹ • _
    rw [spacetime.symm_apply_apply,← Einstein.spacetime_time,← map_smul]
    simp
  have h' : Observer.OrthoFrame (observer D (t,x)).toBilinForm
      (b.map spacetime.symm.toLinearEquiv) := fun i j => by
    refine Eq.trans ?_ (ho i j)
    rw [Exterior.CurvatureModel.observer_form]
    change D.metric (t,x) (spacetime.symm (b i)) (spacetime.symm (b j)) +
      2 * (D.metric (t,x) (D.T (t,x)) (spacetime.symm (b i)) *
        D.metric (t,x) (D.T (t,x)) (spacetime.symm (b j))) = _
    rw [hm,hm,hm,hT,spacetime.apply_symm_apply,spacetime.apply_symm_apply,Exterior.Fields.observer]
    ring
  rw [← Real.sqrt_sq (size_nonneg D F),size_sq D (p := (t,x)) ht h' F]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun I _ => ?_)
  rw [h,Real.norm_eq_abs,sq_abs]
  refine congrArg (fun a => u a ^ 2) (funext fun i => ?_)
  rw [Basis.map_apply]
  exact (spacetime.apply_symm_apply _).trans (congrFun hb (I i))

/-- The observer lengths of the curvature and of its covariant derivative obey the exterior
curvature bounds of orders zero and one. -/
theorem curvature_lengths {p : Exterior.Parameters} {η : ℝ}
    (hd : Exterior.Input p η (D.cartesian e)) {j : ℕ} {U : Set X} {C₀ C₁ : ℝ} (hx : x ∈ U)
    (h₀ : Exterior.Coefficients.CurvatureBound (D.cartesian e) j 0 U C₀)
    (h₁ : Exterior.Coefficients.CurvatureBound (D.cartesian e) j 1 U C₁) :
    size D (t,x) (D.riem (t,x)) ≤ C₀ * Exterior.radius j ^ (-(5/2:ℝ)) * e j ∧
      size D (t,x) (D.covT (t,x) D.riem).uncurryLeft ≤
        C₁ * Exterior.radius j ^ (-(7/2:ℝ)) * e j := by
  obtain ⟨A,hA⟩ := hd.geometry.extension (mem_domain.mpr ⟨ht,mem_univ x⟩)
  have hc := curvature_cartesian D e ht A hA
  constructor
  · rw [size_cartesian D e ht hd _ _ hc.1]
    refine (h₀ t ht x hx A hA).trans_eq ?_
    rw [Nat.cast_zero,neg_zero,zero_sub]
    rfl
  · have h : size D (t,x) (D.covT (t,x) D.riem).uncurryLeft =
        (D.cartesian e).observerLength (point t x)
          (Chart.curvatureJet (ambient A.N A.G) 1 (point t x)) := by
      refine size_cartesian D e ht hd (r := 4+1) _ _ fun v => ?_
      refine (hc.2 (v 0) (Fin.tail v)).trans ?_
      rw [Fin.cons_self_tail]
    rw [h]
    refine (h₁ t ht x hx A hA).trans_eq ?_
    rw [Nat.cast_one,show (-1 - 5/2 : ℝ) = -(7/2) by norm_num]
    rfl

end Curvature.Strategy.Selected
