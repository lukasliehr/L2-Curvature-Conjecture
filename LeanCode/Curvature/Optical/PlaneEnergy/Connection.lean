import Curvature.Optical.PlaneEnergy.Compatible
import Curvature.Optical.ClosedData.Values
import Curvature.Sharp.Frame.Spatial.Array
import Curvature.Sharp.Frame.Slab

/-!
# The full connection on covariant screen tensors

Combine the time connection and the section connection by linearity in
the direction. The first derivatives of a smooth field are smooth up to
both caps, and the combined connection is metric in every direction.
-/

open Filter Module Set
open scoped ContDiff Topology Matrix
noncomputable section

namespace Curvature.Optical.PlaneEnergy

open Sharp (X)
open Sharp.Frame (basis SlabField Smooth Regular)
open Sharp.Frame.Spatial (array directional gamma path)
open Planar (Base strip Variation)
open Heat.Plane (Comparable Mat)
open Tensor (Entries covar frameMatrix)

variable {K s t : ℝ} {r : ℕ} (H : PlaneEnergy K s) {F G : SlabField 0 r} {z : Base}

theorem section_pair (hf : Smooth s F) (hg : Smooth s G) (hz : z ∈ strip s) (v : X) :
    fderiv ℝ (fun x => H.pair F G (z.1,x)) z.2 v =
      H.pair (fun y => Tensor.insert 0 v (H.gradient F y)) G z +
        H.pair F (fun y => Tensor.insert 0 v (H.gradient G y)) z := by
  obtain ⟨t,x⟩ := z
  let P := H.P t
  have hd : Differentiable ℝ (fun y => H.pair F G (t,y)) :=
    (contDiffOn_univ.mp ((H.pair_smooth hf hg).comp (f := fun y => (t,y))
      (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨hz.1,hy⟩)).differentiable (by simp)
  have hp : path x v 0 = x := Sharp.Frame.Spatial.path_zero x v
  have hN (i j : Fin 2) : Differentiable ℝ (fun y => (P.matrix y)⁻¹ i j) :=
    (contDiffOn_univ.mp ((H.inverse_smooth i j).comp (f := fun y => (t,y))
      (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨hz.1,hy⟩)).differentiable (by simp)
  have hc {f : X → ℝ} (hf : Differentiable ℝ f) :
      HasDerivWithinAt (fun q => f (path x v q)) (fderiv ℝ f x v) univ 0 := by
    have h := (hf (path x v 0)).hasFDerivAt.comp_hasDerivAt 0
      (Sharp.Frame.Spatial.path_derivative x v)
    rw [hp] at h
    exact h.hasDerivWithinAt
  have hv {U : SlabField 0 r} (hU : Smooth s U) : Variation univ 0
      (fun q => array basis (U (t,path x v q))) (directional (fun y => U (t,y)) x v) :=
    fun i j => hc ((hU.slice hz.1 i j).differentiable (by simp))
  have h := moving_pair (S := univ) (t := 0) uniqueDiffWithinAt_univ (P := fun _ => P)
    (y := path x v) (A := Chart.christoffel P.g x v)
    (N := Matrix.of fun i j => fderiv ℝ (fun y => (P.matrix y)⁻¹ i j) x v)
    (fun a b => by
      rw [hp,← P.chart.compatible (mem_univ x) v a b]
      have hg := P.smooth.differentiable (by simp) x
      have h₁ := (hg.hasFDerivAt.clm_apply (hasFDerivAt_const a x)).clm_apply
        (hasFDerivAt_const b x)
      have h₂ := h₁.fderiv
      refine (hc (f := fun y => P.g y a b) fun y =>
        (((P.smooth.differentiable (by simp) y).clm_apply (differentiableAt_const _)).clm_apply
          (differentiableAt_const _))).congr_deriv ?_
      rw [h₂]
      simp)
    (fun i j => hc (hN i j)) (hv hf) (hv hg)
  have he := (hc hd).derivWithin uniqueDiffWithinAt_univ
  have he' := h.derivWithin uniqueDiffWithinAt_univ
  simp only [hp] at he'
  have hs (U : SlabField 0 r) :
      array basis (Tensor.insert 0 v (H.gradient U (t,x))) =
        covar (frameMatrix basis (Chart.christoffel P.g x v)) (array basis (U (t,x)))
          (directional (fun y => U (t,y)) x v) := by
    rw [gradient,Sharp.Frame.spatial_insert]
    exact Sharp.Frame.Spatial.spatial_array P (fun y => U (t,y)) x v
  rw [H.pair_contraction,H.pair_contraction,hs,hs]
  exact he.symm.trans he'

private def lower : (X →L[ℝ] Chart.Form X) →L[ℝ] (X →L[ℝ] Chart.Form X) :=
  LinearMap.toContinuousLinearMap {
    toFun := Chart.koszul
    map_add' u v := by
      ext a b c
      simp only [Chart.koszul_apply,add_apply]
      ring
    map_smul' t v := by
      ext a b c
      simp only [Chart.koszul_apply,smul_apply,smul_eq_mul,RingHom.id_apply]
      ring }

theorem christoffel_smooth :
    ContDiffOn ℝ ∞ (fun z : Base => Chart.christoffel (H.P z.1).g z.2) (strip s) := by
  have hd := Sharp.Frame.Slab.spatial (f := fun t => (H.P t).g) H.time.1 H.metric
  have hi : ContDiffOn ℝ ∞ (fun z : Base => ((H.P z.1).g z.2).inverse) (strip s) :=
    fun z hz => by
      have he : ContDiffAt ℝ ∞ (fun B : Chart.Form X => B.inverse) ((H.P z.1).g z.2) :=
        ((H.P z.1).chart.invertible z.2 (mem_univ _)).contDiffAt_map_inverse
      exact he.comp_contDiffWithinAt z (H.metric z hz)
  exact ((ContinuousLinearMap.compL ℝ X (X →L[ℝ] ℝ) X).contDiff.comp_contDiffOn hi).clm_comp
    (lower.contDiff.comp_contDiffOn hd)

include H in
theorem time_smooth {u : Base → ℝ} (hu : ContDiffOn ℝ ∞ u (strip s)) :
    ContDiffOn ℝ ∞ (fun z : Base => derivWithin (fun q => u (q,z.2)) (Icc 0 s) z.1)
      (strip s) := by
  have hd := hu.fderivWithin (ClosedData.unique H.time.1) (m := ∞) (by simp)
  refine (hd.clm_apply (contDiffOn_const (c := ((1:ℝ),(0:X))))).congr fun z hz => ?_
  exact (ClosedData.time_derivative ((hu.differentiableOn (by simp)) z hz)).derivWithin
    (uniqueDiffOn_Icc H.time.1 _ hz.1)

private theorem covar_smooth {Γ : Base → X →L[ℝ] X} (hΓ : ContDiffOn ℝ ∞ Γ (strip s))
    (hf : Smooth s F) {D : Base → Entries (Fin 2) 0 r}
    (hD : ∀ I J, ContDiffOn ℝ ∞ (fun z => D z I J) (strip s)) (I : Fin 0 → Fin 2)
    (J : Fin r → Fin 2) :
    ContDiffOn ℝ ∞ (fun z => covar (frameMatrix basis (Γ z)) (array basis (F z)) (D z) I J)
      (strip s) := by
  have hc (i j) : ContDiffOn ℝ ∞ (fun z : Base => frameMatrix basis (Γ z) i j) (strip s) := by
    simp only [Tensor.frameMatrix_apply]
    exact (basis.dualBasis i).toContinuousLinearMap.contDiff.comp_contDiffOn
      (hΓ.clm_apply contDiffOn_const)
  simp only [Tensor.covar_apply,array,Matrix.of_apply]
  exact ((hD I J).add (ContDiffOn.sum fun _ _ => ContDiffOn.sum fun _ _ =>
    (hc _ _).mul (hf _ _))).sub (ContDiffOn.sum fun _ _ => ContDiffOn.sum fun _ _ =>
      (hc _ _).mul (hf _ _))

theorem Dt_smooth (hf : Smooth s F) : Smooth s (H.Dt F) := by
  intro I J
  simp only [Dt,SectionCurl.Dt,LinearEquiv.apply_symm_apply]
  exact covar_smooth H.connection hf (fun I J => H.time_smooth (hf I J)) I J

theorem DL_smooth (hf : Smooth s F) : Smooth s (H.DL F) := by
  intro I J
  simp only [DL,map_smul,Pi.smul_apply,smul_eq_mul]
  exact (H.smooth.inv fun z hz => ((by norm_num : (0:ℝ) < 1/2).trans_le (H.lapse z hz).1).ne').mul
    (H.Dt_smooth hf I J)

theorem gradient_smooth (hf : Smooth s F) : Smooth s (H.gradient F) := by
  intro I J
  have he (z : Base) : Tensor.components basis 0 (r+1) (H.gradient F z) (I,J) =
      covar (gamma (H.P z.1) z.2 (basis (J 0))) (array basis (F z))
        (directional (fun x => F (z.1,x)) z.2 (basis (J 0))) I (Fin.tail J) := by
    have h := Tensor.insert_basis basis (H.gradient F z) (J 0) I (Fin.tail J)
    rw [Fin.cons_self_tail] at h
    rw [← h,gradient,Sharp.Frame.spatial_insert,
      ← Sharp.Frame.Spatial.spatial_array (H.P z.1) (fun y => F (z.1,y)) z.2 (basis (J 0))]
    rfl
  simp only [he]
  exact covar_smooth (H.christoffel_smooth.clm_apply contDiffOn_const) hf (fun I J =>
    (Sharp.Frame.Slab.spatial (f := fun t x => Tensor.components basis 0 r (F (t,x)) (I,J))
      H.time.1 (hf I J)).clm_apply contDiffOn_const) I (Fin.tail J)

theorem insert_smooth {W : SlabField 0 (r+1)} (hw : Smooth s W) (v : X) :
    Smooth s (fun z => Tensor.insert 0 v (W z)) := by
  intro I J
  simp only [Tensor.insert_first]
  exact ContDiffOn.sum fun a _ => contDiffOn_const.mul (hw _ _)

/-- The covariant derivative in an arbitrary direction of the slab. -/
def cov (F : SlabField 0 r) (v : Base) : SlabField 0 r :=
  fun z => v.1 • H.Dt F z + Tensor.insert 0 v.2 (H.gradient F z)

theorem cov_smooth (hf : Smooth s F) (v : Base) : Smooth s (H.cov F v) :=
  ((H.Dt_smooth hf).smul v.1).add (insert_smooth (H.gradient_smooth hf) v.2)

/-- The combined connection is metric in every direction, also at the caps. -/
theorem pair_derivative (hf : Smooth s F) (hg : Smooth s G) (hz : z ∈ strip s) (v : Base) :
    fderivWithin ℝ (H.pair F G) (strip s) z v =
      H.pair (H.cov F v) G z + H.pair F (H.cov G v) z := by
  have hd := (H.pair_smooth hf hg).differentiableOn (by simp) z hz
  have ht := ((ClosedData.time_derivative hd).derivWithin
    (uniqueDiffOn_Icc H.time.1 _ hz.1)).symm.trans
      ((H.time_pair hf hg hz.1 z.2).derivWithin (uniqueDiffOn_Icc H.time.1 _ hz.1))
  have hx := (congrArg (fun L : X →L[ℝ] ℝ => L v.2)
    (ClosedData.slice_fderiv hz.1 hd).fderiv).symm.trans (H.section_pair hf hg hz v.2)
  have hv : v = v.1 • ((1:ℝ),(0:X)) + (0,v.2) := by ext <;> simp
  change fderivWithin ℝ (H.pair F G) (strip s) z (1,0) = _ at ht
  change fderivWithin ℝ (H.pair F G) (strip s) z (0,v.2) = _ at hx
  conv_lhs => rw [hv,map_add,map_smul,ht,hx]
  simp only [pair,cov,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

end Curvature.Optical.PlaneEnergy
