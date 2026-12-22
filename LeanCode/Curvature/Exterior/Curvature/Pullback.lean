import Curvature.Exterior.GraphGeometry.Isometry
import Curvature.Geometry.CurvatureTransport

/-!
# Curvature under the spatial and temporal dilation

For `st:fd094-1:curvature` keep the original physical extension
through the dilation. Each covariant derivative contributes one more
factor of the length scale, also in its connection terms. The final
comparison uses the actual differential within the source cylinder.
-/

open Set
open scoped Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior.CurvatureModel

open Einstein (X SpatialVector Sym metric)
open Einstein.BottomConstraints (NormalExtension ambient)
open Chart (christoffel curvatureJet covDeriv slotAction)

private theorem apply_covariant {q : ℕ} (Γ : X → X →L[ℝ] X →L[ℝ] X)
    (T : X → X [×q]→L[ℝ] ℝ) (z : X) (v : Fin (q+1) → X) :
    covDeriv Γ T z v = fderiv ℝ T z (v 0) (Fin.tail v) -
      slotAction (E := X) q (Γ z (v 0)) (T z) (Fin.tail v) := rfl

private theorem dilation_step {q : ℕ} (g : X → Chart.Form X) (R : ℝ) (c : SpatialVector)
    (a : ℝ) (T : X → X [×q]→L[ℝ] ℝ) :
    covDeriv (christoffel (g ∘ placement R c)) (a • (T ∘ placement R c)) =
      (a * lengthScale R) • (covDeriv (christoffel g) T ∘ placement R c) := by
  funext z
  ext v
  have hd := congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := T ∘ placement R c) a) z
  simp only [Pi.smul_apply,smul_apply,Function.comp_apply,apply_covariant,hd,
    Rescale.derivative,Rescale.connection,map_smul,smul_eq_mul]
  ring

theorem dilation (g : X → Chart.Form X) (R : ℝ) (c : SpatialVector) (m : ℕ) :
    curvatureJet (g ∘ placement R c) m =
      lengthScale R ^ (m+2) • (curvatureJet g m ∘ placement R c) := by
  induction m with
  | zero =>
    funext z
    ext v
    change Chart.curvature (g ∘ placement R c) z v =
      lengthScale R ^ 2 • Chart.curvature g (placement R c z) v
    rw [Chart.curvature_apply,Chart.curvature_apply,Rescale.curvature,map_smul,smul_apply]
    rfl
  | succ m ih =>
    change covDeriv (christoffel (g ∘ placement R c)) (curvatureJet (g ∘ placement R c) m) =
      lengthScale R ^ ((m+2)+1) • (covDeriv (christoffel g) (curvatureJet g m) ∘ placement R c)
    rw [ih,dilation_step,pow_succ _ (m+2)]

def scaledExtension {S R : ℝ} {n : X → ℝ} {g : X → Sym 3} (hR : 0 < R)
    (c : SpatialVector) (A : NormalExtension S univ n g) :
    NormalExtension (S / lengthScale R) univ (n ∘ placement R c) (g ∘ placement R c) where
  V := placement R c ⁻¹' A.V
  openSet := A.openSet.preimage (Rescale.placement_smooth _ _).continuous
  N := A.N ∘ placement R c
  G := A.G ∘ placement R c
  lapse := A.lapse.comp (Rescale.placement_smooth _ _).contDiffOn (mapsTo_preimage _ _)
  spatial := A.spatial.comp (Rescale.placement_smooth _ _).contDiffOn (mapsTo_preimage _ _)
  positive := fun _ hz => A.positive _ hz
  definite := fun _ hz => A.definite _ hz
  lapse_eq := fun _ hz => A.lapse_eq ⟨Rescale.maps_domain _ hR c hz.1,hz.2⟩
  spatial_eq := fun _ hz => A.spatial_eq ⟨Rescale.maps_domain _ hR c hz.1,hz.2⟩

variable {p : Parameters} {η τ M : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector}
    {C : ℕ → ℝ} (d : Comparison p η f j c τ M C) {z : X}

/-- The equality holds on both caps and in all ambient slots. -/
theorem pullback (hz : z ∈ source f j) (A : NormalExtension f.S univ f.n f.g)
    (ha : placement (radius j) c z ∈ A.V) (m : ℕ) (v : Fin (4+m) → X) :
    curvatureJet (ambient A.N A.G) m (placement (radius j) c z) v *
        lengthScale (radius j) ^ (m+2) =
      curvatureJet (metric d.G) m (d.F z) (fun i => fderivWithin ℝ d.F (source f j) z (v i)) := by
  obtain ⟨F,U,V,hu,_,P,hF,hd⟩ :=
    d.graph_pullback_extension hz (scaledExtension (radius_pos j) c A) ha
  have hx : z ∈ source f j ∩ U := ⟨hz,hu⟩
  have he := P.curvatureJet_map m hx v
  rw [hF hx,hd hx] at he
  refine Eq.trans ?_ he
  change _ = curvatureJet (ambient A.N A.G ∘ placement (radius j) c) m z v
  rw [dilation,Pi.smul_apply,Function.comp_apply,smul_apply,smul_eq_mul,mul_comm]

end Curvature.Exterior.CurvatureModel
