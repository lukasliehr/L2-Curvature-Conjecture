import Curvature.Optical.SectionCurl.Commutator.Tensors

/-!
# The spatial slot rules without a global comparison constant

For `st:alignment:commutator`, work in the identity chart of each
fixed-time metric. In particular the derivative of the time form
agrees with the section derivative used to define its curl.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.SectionCurl.Commutator

open Sharp (X)
open Sharp.Frame (basis SlabField)
open Sharp.Frame.Spatial (array directional preferred_eq model_eq inChart_eq)
open Chart (Form Lin)
open Tensor (oneFormEquiv ofBilinear)

local notation "R" => 𝓘(ℝ,X)

theorem spatial_array {g : X → Form X} (hg : IsRiemannian R (fun x => g x))
    {q : ℕ} (F : X → Tensor X 0 q) (x v : X) :
    array basis (spatial hg F x v) =
      Tensor.covar (Tensor.frameMatrix basis (Chart.christoffel g x v))
        (array basis (F x)) (directional F x v) := by
  ext i j
  erw [array,Matrix.of_apply,spatial,Tensor.covAt,preferred_eq,LinearEquiv.apply_symm_apply,
    model_eq,Tensor.covarAt,Tensor.gamma]
  have hc : Curvature.Atlas.coefficients (chartAt X x) (fun y => g y) = g :=
    Temporal.Interior.coefficients_refl _
  have hW : Tensor.chartArray basis (chartAt X x) (fun y => F y) x = array basis (F x) := by
    ext a b
    rw [Tensor.chartArray,Matrix.of_apply,inChart_eq]
    rfl
  have hD : Tensor.directional basis (chartAt X x) (fun y => F y) x v = directional F x v := by
    ext a b
    rw [Tensor.directional,Matrix.of_apply,inChart_eq]
    rfl
  erw [hc,show chartAt X x x = x from rfl,hW,hD]

variable {J : Time.Domain} {γ : Base → Form X} {z : Base}
    {ξ : Base → One} {F : Base → Form X}

theorem spatial_covector (hξ : ContDiffOn ℝ ∞ ξ (strip J)) (hz : z ∈ strip J)
    (hg : IsRiemannian R (fun y => γ (z.1,y))) (a : X) :
    spatial hg (slice (covector ξ) z.1) z.2 a =
      (oneFormEquiv X).symm (gradOne J γ ξ z a).toLinearMap := by
  have hd : directional (slice (covector ξ) z.1) z.2 a =
      array basis ((oneFormEquiv X).symm (D J (Z a) ξ z).toLinearMap) := by
    ext i j
    simp only [directional,array,Matrix.of_apply,covector,one_component,slice]
    have h := D_space (hξ.clm_apply (contDiffOn_const (c := basis (j 0)))) hz a
    rw [D_eval _ hz hξ] at h
    exact h.symm
  apply (Tensor.components basis _ _).injective
  funext ij
  obtain ⟨i,j⟩ := ij
  change array basis (spatial hg _ _ _) i j = _
  erw [spatial_array (g := slice γ z.1) hg,hd,one_component]
  exact action_one _ _ _ i j

theorem spatialGradient_covector (hξ : ContDiffOn ℝ ∞ ξ (strip J)) (hz : z ∈ strip J)
    (hg : IsRiemannian R (fun y => γ (z.1,y))) :
    spatialGradient hg (slice (covector ξ) z.1) z.2 = tensor (gradOne J γ ξ) z := by
  apply Optical.ext
  intro u
  rw [value_two,value_two,tensor_apply,bilinear_apply]
  have hh (T : Tensor X 0 2) (a b : X) :
      value T ![a,b] = oneFormEquiv X (Tensor.insert 0 a T) b := by
    rw [← Tensor.insert_oneForm,Tensor.scalarEquiv_apply _ Fin.elim0 Fin.elim0]
    change value T _ = value (Tensor.insert 0 b (Tensor.insert 0 a T)) _
    rw [value_insert,value_insert]
    exact congrArg (value T) (by funext i; fin_cases i <;> rfl)
  rw [hh,spatial_insert,spatial_covector hξ hz hg,LinearEquiv.apply_symm_apply]
  rfl

theorem spatial_tensor (hF : ContDiffOn ℝ ∞ F (strip J)) (hz : z ∈ strip J)
    (hg : IsRiemannian R (fun y => γ (z.1,y))) (a : X) :
    spatial hg (slice (tensor F) z.1) z.2 a =
      ofBilinear (correct (Γ γ z a) (F z) (D J (Z a) F z)).toBilinForm := by
  have hd : directional (slice (tensor F) z.1) z.2 a =
      array basis (ofBilinear (D J (Z a) F z).toBilinForm) := by
    ext i j
    simp only [directional,array,Matrix.of_apply,tensor,two_component,slice]
    have h := D_space ((hF.clm_apply (contDiffOn_const (c := basis (j 0)))).clm_apply
      (contDiffOn_const (c := basis (j 1)))) hz a
    rw [D_eval₂ _ hz hF] at h
    exact h.symm
  apply (Tensor.components basis _ _).injective
  funext ij
  obtain ⟨i,j⟩ := ij
  change array basis (spatial hg _ _ _) i j = _
  erw [spatial_array (g := slice γ z.1) hg,hd,two_component]
  exact action_two _ _ _ i j

namespace Metric
variable (h : Metric J γ)
include h

theorem spatial_K (hz : z ∈ strip J) (a b c : X) :
    bilinear (spatial (h.positive _ hz.1) (slice (tensor (K J γ)) z.1) z.2 a) b c =
      nablaK J γ z a b c := by
  rw [spatial_tensor h.K_smooth hz (h.positive _ hz.1),bilinear_ofBilinear]
  rfl

theorem curl_K (hz : z ∈ strip J) (a b c : X) :
    value (curl (h.positive _ hz.1) (slice (tensor (K J γ)) z.1) z.2) ![a,c,b] =
      nablaK J γ z c a b - nablaK J γ z b a c := by
  rw [curl_apply,h.spatial_K hz,h.spatial_K hz]

end Metric
end Curvature.Optical.SectionCurl.Commutator
