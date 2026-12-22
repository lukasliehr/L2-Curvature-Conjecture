import Curvature.Optical.Planar.Weak.Basic
import Curvature.Optical.ClosedData.Values

/-!
# Local integrability and classical tensor derivatives on the plane

For `st:planar:setting`, only joint smoothness of the metric and its
pointwise inverse are used in forming the spatial matrix action.
The classical covariant derivative gives the same test identities
in every rank on the slab and on each leaf.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Planar

open Sharp (X openSlab slab)
open Sharp.Frame

open Heat.Plane (Comparable)
open Sobolev (HasWeakDeriv)

variable {K T : ℝ} {p q : ℕ}

theorem open_subset : (openSlab T : Set Base) ⊆ strip T :=
  fun _ hz => ⟨Ioo_subset_Icc_self hz.1,hz.2⟩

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

namespace Geometry

variable (A : Geometry K T)

theorem christoffel :
    ContDiffOn ℝ ∞ (fun z : Base => Chart.christoffel (A.P z.1).g z.2) (strip T) := by
  have hd := Slab.spatial (f := fun t => (A.P t).g) A.time.1 A.metric
  have hi : ContDiffOn ℝ ∞ (fun z : Base => ((A.P z.1).g z.2).inverse) (strip T) :=
    fun z hz => by
      have he : ContDiffAt ℝ ∞ (fun B : Chart.Form X => B.inverse) ((A.P z.1).g z.2) :=
        ((A.P z.1).chart.invertible z.2 (mem_univ _)).contDiffAt_map_inverse
      exact he.comp_contDiffWithinAt z (A.metric z hz)
  exact ((ContinuousLinearMap.compL ℝ X (X →L[ℝ] ℝ) X).contDiff.comp_contDiffOn hi).clm_comp
    (lower.contDiff.comp_contDiffOn hd)

theorem time_coeff (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => Tensor.frameMatrix basis (A.B z) i j) (strip T) := by
  simp only [Tensor.frameMatrix_apply]
  exact (basis.dualBasis i).toContinuousLinearMap.contDiff.comp_contDiffOn
    (A.connection.clm_apply (contDiffOn_const (c := basis j)))

theorem spatial_coeff (k i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : Base => Spatial.gamma (A.P z.1) z.2 (basis k) i j) (strip T) := by
  simp only [Spatial.gamma,Tensor.frameMatrix_apply]
  exact (basis.dualBasis i).toContinuousLinearMap.contDiff.comp_contDiffOn
    ((A.christoffel.clm_apply (contDiffOn_const (c := basis k))).clm_apply
      (contDiffOn_const (c := basis j)))

theorem time_correction {F : SlabField p q} (hf : LocallyIntegrableField volume (openSlab T) F) :
    LocallyIntegrableField volume (openSlab T)
      (fun z => action (Tensor.frameMatrix basis (A.B z)) p q (F z)) :=
  hf.action (fun i j => ((A.time_coeff i j).mono open_subset).continuousOn)

theorem spatial_correction {F : SlabField p q} (hf : LocallyIntegrableField volume (openSlab T) F)
    (k : Fin 2) : LocallyIntegrableField volume (openSlab T)
      (fun z => action (Spatial.gamma (A.P z.1) z.2 (basis k)) p q (F z)) :=
  hf.action (fun i j => ((A.spatial_coeff k i j).mono open_subset).continuousOn)

theorem time_component (F : SlabField p q) (z : Base) (i : Word p) (j : Word q) :
    Tensor.components basis p q (A.Dt F z - action (Tensor.frameMatrix basis (A.B z)) p q
      (F z)) (i,j) =
      derivWithin (fun t => Tensor.components basis p q (F (t,z.2)) (i,j)) (Icc 0 T) z.1 := by
  rw [map_sub,Pi.sub_apply,action_apply,Dt,SectionCurl.Dt,LinearEquiv.apply_symm_apply,
    Tensor.covar_apply]
  simp only [Matrix.of_apply,Spatial.array]
  ring

theorem Dt_const (U : Tensor X p q) {z : Base} (hz : z ∈ strip T) :
    A.Dt (fun _ => U) z = action (Tensor.frameMatrix basis (A.B z)) p q U := by
  apply sub_eq_zero.mp
  apply (Tensor.components basis p q).injective
  funext ij
  rw [map_zero,Pi.zero_apply,A.time_component]
  exact (hasDerivWithinAt_const _ _ _).derivWithin (uniqueDiffOn_Icc A.time.1 _ hz.1)

theorem weakTime_classical {F : SlabField p q} (hf : Smooth T F) :
    WeakTime T A.B F (A.Dt F) := by
  intro i j
  letI : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hh := (hf i j).mono (open_subset (T := T))
  refine (Sobolev.hasWeakDeriv_of_contDiffOn (hh.of_le (by simp)) ((1,0) : Base)).congr
    EventuallyEq.rfl ?_
  filter_upwards [ae_restrict_mem (openSlab T).isOpen.measurableSet] with z hz
  rw [A.time_component]
  have h := ClosedData.time_derivative ((hf i j).differentiableOn (by simp) _ (open_subset hz))
  rw [fderivWithin_of_mem_nhds (show ClosedData.cylinder 0 T X ∈ 𝓝 z from mem_of_superset ((openSlab T).isOpen.mem_nhds hz)
    open_subset)] at h
  exact (h.derivWithin (uniqueDiffOn_Icc A.time.1 _ (open_subset hz).1)).symm

end Geometry

theorem leaf_correction (P : Comparable K) {F : X → Tensor X p q}
    (hf : LocallyIntegrableField volume ⊤ F) (k : Fin 2) :
    LocallyIntegrableField volume ⊤
      (fun x => action (Spatial.gamma P x (basis k)) p q (F x)) := by
  apply hf.action
  intro i j
  simp only [Spatial.gamma,Tensor.frameMatrix_apply]
  exact ((basis.dualBasis i).toContinuousLinearMap.contDiff.comp_contDiffOn
    ((P.chart.smooth_christoffel.clm_apply (contDiffOn_const (c := basis k))).clm_apply
      (contDiffOn_const (c := basis j)))).continuousOn

theorem spatial_component (P : Comparable K) (F : X → Tensor X p q) (x : X)
    (k : Fin 2) (i : Word p) (j : Word q) :
    Tensor.components basis p q (Tensor.insert 0 (basis k) (spatialGradient P F x) -
      action (Spatial.gamma P x (basis k)) p q (F x)) (i,j) =
      fderiv ℝ (fun y => Tensor.components basis p q (F y) (i,j)) x (basis k) := by
  rw [Sharp.Frame.spatial_insert,map_sub,Pi.sub_apply,action_apply]
  have he := congrArg (fun A => A i j) (Spatial.spatial_array P F x (basis k))
  simp only [Spatial.array,Matrix.of_apply,Tensor.covar_apply,Spatial.directional] at he
  rw [he]
  ring

theorem weakLeaf_classical (P : Comparable K) {F : X → Tensor X p q} (hf : Regular F) :
    WeakLeaf P F (spatialGradient P F) := by
  intro k i j
  simp only [spatial_component]
  exact Sobolev.hasWeakDeriv_of_contDiffOn ((hf i j).of_le (by simp)).contDiffOn _

theorem Geometry.weakSpace_classical (A : Geometry K T) {F : SlabField p q} (hf : Smooth T F) :
    WeakSpace T A.P F (fun z => spatialGradient (A.P z.1) (fun y => F (z.1,y)) z.2) := by
  intro k i j
  letI : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hh := (hf i j).mono (open_subset (T := T))
  refine (Sobolev.hasWeakDeriv_of_contDiffOn (hh.of_le (by simp)) ((0,basis k) : Base)).congr
    EventuallyEq.rfl ?_
  filter_upwards [ae_restrict_mem (openSlab T).isOpen.measurableSet] with z hz
  have h := ClosedData.slice_fderiv (open_subset hz).1
    ((hf i j).differentiableOn (by simp) _ (open_subset hz))
  rw [fderivWithin_of_mem_nhds (show ClosedData.cylinder 0 T X ∈ 𝓝 z from mem_of_superset ((openSlab T).isOpen.mem_nhds hz)
    open_subset)] at h
  rw [spatial_component,h.fderiv]
  rfl

end Curvature.Optical.Planar
