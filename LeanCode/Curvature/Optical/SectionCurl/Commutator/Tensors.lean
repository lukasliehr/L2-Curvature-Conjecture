import Curvature.Optical.SectionCurl.Commutator.One

/-!
# The one-slot and two-slot tensor rules on the plane

For `st:alignment:commutator` identify the continuous linear
expressions with the component rules of the actual section tensors.
The same algebra applies in the coordinate chart for both directions
of differentiation.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.SectionCurl.Commutator

open Sharp (X)
open Sharp.Frame (basis SlabField)
open Sharp.Frame.Spatial (array directional)
open Chart (Form Lin)
open Tensor (oneFormEquiv ofBilinear)

def covector (ξ : Base → One) : SlabField 0 1 :=
  fun z => (oneFormEquiv X).symm (ξ z).toLinearMap

def tensor (F : Base → Form X) : SlabField 0 2 := fun z => ofBilinear (F z).toBilinForm

theorem covector_apply (ξ : Base → One) (z : Base) (a : X) :
    oneFormEquiv X (covector ξ z) a = ξ z a := by
  rw [covector,LinearEquiv.apply_symm_apply]
  rfl

theorem tensor_apply (F : Base → Form X) (z : Base) (a b : X) :
    bilinear (tensor F z) a b = F z a b :=
  bilinear_ofBilinear _ _ _

theorem tensor_eq {F : SlabField 0 2} {G : Base → Form X} {z : Base}
    (h : ∀ a b, bilinear (F z) a b = G z a b) : F z = tensor G z := by
  apply Optical.ext
  intro u
  rw [value_two,value_two,h,tensor_apply]

theorem one_component (ξ : One) (i : Fin 0 → Fin 2) (j : Fin 1 → Fin 2) :
    Tensor.components basis 0 1 ((oneFormEquiv X).symm ξ.toLinearMap) (i,j) =
      ξ (basis (j 0)) := by
  rw [Tensor.oneForm_component,LinearEquiv.apply_symm_apply]
  rfl

theorem two_component (F : Form X) (i : Fin 0 → Fin 2) (j : Fin 2 → Fin 2) :
    Tensor.components basis 0 2 (ofBilinear F.toBilinForm) (i,j) =
      F (basis (j 0)) (basis (j 1)) := by
  rw [Tensor.components_eq_evaluate,Tensor.ofBilinear_apply]
  rfl

theorem action_one (A : Lin X X) (ξ η : One) (i : Fin 0 → Fin 2) (j : Fin 1 → Fin 2) :
    Tensor.covar (Tensor.frameMatrix basis A)
      (array basis ((oneFormEquiv X).symm ξ.toLinearMap))
      (array basis ((oneFormEquiv X).symm η.toLinearMap)) i j =
      (η - ξ.comp A) (basis (j 0)) := by
  rw [Tensor.covar_apply,Finset.univ_eq_empty (α := Fin 0),Finset.sum_empty,add_zero,
    Fin.sum_univ_one]
  simp only [array,Matrix.of_apply,one_component,Tensor.frameMatrix_apply,Function.update_self,
    Basis.dualBasis_apply,sub_apply,ContinuousLinearMap.comp_apply]
  conv_rhs => rw [← basis.sum_repr (A (basis (j 0)))]
  simp only [map_sum,map_smul,smul_eq_mul]

def correct (A : Lin X X) (F G : Form X) :=
  G - (F.comp A + (A.precomp ℝ).comp F)

theorem correct_apply (A : Lin X X) (F G : Form X) (a b : X) :
    correct A F G a b = G a b - (F (A a) b + F a (A b)) := rfl

theorem action_two (A : Lin X X) (F G : Form X) (i : Fin 0 → Fin 2) (j : Fin 2 → Fin 2) :
    Tensor.covar (Tensor.frameMatrix basis A)
      (array basis (ofBilinear F.toBilinForm))
      (array basis (ofBilinear G.toBilinForm)) i j =
      correct A F G (basis (j 0)) (basis (j 1)) := by
  rw [Tensor.covar_apply,Finset.univ_eq_empty (α := Fin 0),Finset.sum_empty,add_zero,
    Fin.sum_univ_two,correct_apply]
  simp only [array,Matrix.of_apply,two_component,Tensor.frameMatrix_apply,Function.update_self,
    Function.update_of_ne (by decide : (1:Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0:Fin 2) ≠ 1),Basis.dualBasis_apply]
  congr 2
  · conv_rhs => rw [← basis.sum_repr (A (basis (j 0)))]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
  · conv_rhs => rw [← basis.sum_repr (A (basis (j 1)))]
    simp only [map_sum,map_smul,smul_eq_mul]

variable {J : Time.Domain} {γ : Base → Form X} {z : Base}
    {ξ : Base → One} {F : Base → Form X}

theorem Dt_covector (hξ : ContDiffOn ℝ ∞ ξ (strip J)) (hz : z ∈ strip J) :
    Dt J.carrier (A J γ) (covector ξ) z = covector (timeOne J γ ξ) z := by
  apply (Tensor.components basis _ _).injective
  funext ij
  obtain ⟨i,j⟩ := ij
  have he : (Matrix.of fun i j => derivWithin (fun t =>
      Tensor.components basis 0 1 (covector ξ (t,z.2)) (i,j)) J.carrier z.1) =
      array basis ((oneFormEquiv X).symm (D J T ξ z).toLinearMap) := by
    ext a b
    simp only [Matrix.of_apply,array,covector,one_component]
    have h := (D_time (hξ.clm_apply (contDiffOn_const (c := basis (b 0)))) hz).derivWithin
      (J.uniqueDiff _ hz.1)
    rw [D_eval T hz hξ] at h
    exact h
  rw [Dt,LinearEquiv.apply_symm_apply,he]
  simp only [covector,one_component]
  exact action_one _ _ _ i j

theorem Dt_tensor (hF : ContDiffOn ℝ ∞ F (strip J)) (hz : z ∈ strip J) (a b : X) :
    bilinear (Dt J.carrier (A J γ) (tensor F) z) a b = timeTwo J γ F z a b := by
  let G := correct (A J γ z) (F z) (D J T F z)
  have he : (Matrix.of fun i j => derivWithin (fun t =>
      Tensor.components basis 0 2 (tensor F (t,z.2)) (i,j)) J.carrier z.1) =
      array basis (ofBilinear (D J T F z).toBilinForm) := by
    ext i j
    simp only [Matrix.of_apply,array,tensor,two_component]
    have h := (D_time ((hF.clm_apply (contDiffOn_const (c := basis (j 0)))).clm_apply
      (contDiffOn_const (c := basis (j 1)))) hz).derivWithin (J.uniqueDiff _ hz.1)
    rw [D_eval₂ T hz hF] at h
    exact h
  have hh : Dt J.carrier (A J γ) (tensor F) z = ofBilinear G.toBilinForm := by
    apply (Tensor.components basis _ _).injective
    funext ij
    obtain ⟨i,j⟩ := ij
    rw [Dt,LinearEquiv.apply_symm_apply,he,two_component]
    exact action_two _ _ _ i j
  rw [hh,bilinear_ofBilinear]
  rfl

end Curvature.Optical.SectionCurl.Commutator
