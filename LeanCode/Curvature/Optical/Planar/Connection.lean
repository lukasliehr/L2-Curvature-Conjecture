import Curvature.Optical.Planar.Parallel
import Curvature.Optical.ClosedData.Values

/-!
# The tensor time connection of a matrix field

The connection is the actual slot formula on all tensors. In a
parallel frame its product and contraction rules follow from ordinary
scalar differentiation, including the time endpoints.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Planar.Geometry

open Sharp (X slab xt)
open Sharp.Frame (SlabField Basis₂ Slab Smooth frameLength densityBound basis Word components
  components_apply components_append words TimeConnection)
open Sharp.Frame.Spatial (array)
open Sharp.Frame.SlabField (vector coordinate)
open Tensor (transition transition_id transition_comp transition_inv frameMatrix)
open Heat.Plane (Comparable)

variable {K T t : ℝ} (A : Geometry K T) {p q : ℕ}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem time_regular {u : Base → ℝ} (ht : 0 < T) (hu : ContDiffOn ℝ ∞ u (strip T)) :
    ContDiffOn ℝ ∞ (fun z : Base => derivWithin (fun t => u (t,z.2)) (Icc 0 T) z.1)
      (strip T) := by
  have hd := hu.fderivWithin (ClosedData.unique ht) (m := ∞) (by simp)
  refine (hd.clm_apply (contDiffOn_const (c := ((1:ℝ),(0:X))))).congr ?_
  intro z hz
  exact (ClosedData.time_derivative ((hu.differentiableOn (by simp)) z hz)).derivWithin
    (uniqueDiffOn_Icc ht _ hz.1)

theorem Dt_regular {F : SlabField p q} (hf : Smooth T F) : Smooth T (A.Dt F) := by
  intro I J
  have hc (i j) : ContDiffOn ℝ ∞ (fun z : Base => frameMatrix basis (A.B z) i j) (strip T) := by
    simp only [Tensor.frameMatrix_apply]
    exact (basis.dualBasis i).toContinuousLinearMap.contDiff.comp_contDiffOn
      (A.connection.clm_apply contDiffOn_const)
  simp only [Dt,SectionCurl.Dt,LinearEquiv.apply_symm_apply,Tensor.covar_apply,array,Matrix.of_apply]
  refine ContDiffOn.sub (ContDiffOn.add (time_regular A.time.1 (hf _ _)) ?_) ?_
  · exact ContDiffOn.sum fun _ _ => ContDiffOn.sum fun _ _ => (hc _ _).mul (hf _ _)
  · exact ContDiffOn.sum fun _ _ => ContDiffOn.sum fun _ _ => (hc _ _).mul (hf _ _)

theorem Dt_scalar {F : SlabField 0 0} (hf : Smooth T F) (ht : t ∈ Icc 0 T) (x : X) :
    HasDerivWithinAt (fun r => Tensor.scalarEquiv X (F (r,x)))
      (Tensor.scalarEquiv X (A.Dt F (t,x))) (Icc 0 T) t := by
  simpa only [Tensor.scalar_component] using
    A.entry_time hf ht x Fin.elim0 Fin.elim0

theorem Dt_product {p' q' : ℕ} {F : SlabField p q} {G : SlabField p' q'}
    (hf : Smooth T F) (hg : Smooth T G) (ht : t ∈ Icc 0 T) (x : X) :
    A.Dt (SlabField.product F G) (t,x) = Tensor.product (A.Dt F (t,x)) (G (t,x)) +
      Tensor.product (F (t,x)) (A.Dt G (t,x)) := by
  apply (Tensor.components (A.e t x) _ _).injective
  funext ⟨U,V⟩
  obtain ⟨⟨I,I'⟩,rfl⟩ := (Fin.appendEquiv p p').surjective U
  obtain ⟨⟨J,J'⟩,rfl⟩ := (Fin.appendEquiv q q').surjective V
  have he := A.entry_time (hf.product hg) ht x (Fin.append I I') (Fin.append J J')
  simp only [SlabField.product,Tensor.product_components] at he
  rw [map_add,Pi.add_apply]
  change _ = Tensor.components _ _ _ _ (Fin.append I I',Fin.append J J') +
    Tensor.components _ _ _ _ (Fin.append I I',Fin.append J J')
  rw [Tensor.product_components,Tensor.product_components]
  have h := (A.entry_time hf ht x I J).mul (A.entry_time hg ht x I' J')
  have hu := uniqueDiffOn_Icc A.time.1 _ ht
  exact (he.derivWithin hu).symm.trans (h.derivWithin hu)

theorem Dt_contract {F : SlabField (p+1) (q+1)} (hf : Smooth T F)
    (i : Fin (p+1)) (j : Fin (q+1)) (ht : t ∈ Icc 0 T) (x : X) :
    A.Dt (SlabField.contract i j F) (t,x) = Tensor.contract i j (A.Dt F (t,x)) := by
  apply (Tensor.components (A.e t x) _ _).injective
  funext ⟨I,J⟩
  rw [Tensor.contract_components]
  have he := A.entry_time (hf.contract i j) ht x I J
  simp only [SlabField.contract,Tensor.contract_components] at he
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) fun a _ => A.entry_time hf ht x
    (i.insertNth (α := fun _ => Fin 2) a I) (j.insertNth (α := fun _ => Fin 2) a J)
  have hu := uniqueDiffOn_Icc A.time.1 _ ht
  exact (he.derivWithin hu).symm.trans (h.derivWithin hu)

theorem Dt_metric (ht : t ∈ Icc 0 T) (x : X) :
    A.Dt (fun z => Tensor.ofBilinear ((A.P z.1).g z.2).toBilinForm) (t,x) = 0 :=
  ParallelFrame.dt_metric A.time.1 ht (γ := fun z => (A.P z.1).g z.2) (A.compatible t ht x)

def timeConnection (hρ : A.Density) : TimeConnection (A.toSlab hρ) where
  D := A.Dt
  regular := A.Dt_regular
  scalar hf _ ht x := A.Dt_scalar hf ht x
  product hf hg _ ht x := A.Dt_product hf hg ht x
  contract hf i j _ ht x := A.Dt_contract hf i j ht x
  metric _ ht x := A.Dt_metric ht x
  parallel i t ht x := A.parallel (t,x) ⟨ht,trivial⟩ i

end Curvature.Optical.Planar.Geometry
