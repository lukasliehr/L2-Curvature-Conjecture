import Curvature.Initial.SelectedAngular.Basic
import Curvature.Initial.ForcedStrip.Angular.Round

/-!
# Round Hessian from the great-circle diagonal

Polarizing the diagonal bound and using the parallelogram
identity preserves its constant for arbitrary pairs of unit
tangent vectors.
-/

open Filter Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SelectedRound
open Angular (Sphere planeAt identifyPlane tangentIncl)
open Parabolic.Graph (Ambient)
open ForcedStrip (Direction)
open SelectedAngular (Seed ArcBounds Pointwise jet mixed hessian)
open Coercivity (radial radial_smooth radial_unit symbol symbol_apply)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


section Polarization
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℝ} (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hd : ∀ v, ‖v‖ = 1 → |B v v| ≤ M)
include hd

theorem diagonal (v : E) : |B v v| ≤ M * ‖v‖^2 := by
  by_cases hv : v = 0
  · simp [hv]
  have he := hd _ (NormedSpace.norm_normalize_eq_one_iff.mpr hv)
  have ht := mul_le_mul_of_nonneg_right he (sq_nonneg ‖v‖)
  refine le_trans (le_of_eq ?_) ht
  conv_lhs => rw [← NormedSpace.norm_smul_normalize v,map_smul,map_smul,smul_apply]
  rw [smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,abs_of_nonneg (norm_nonneg _)]
  ring

theorem polarize (hs : ∀ u v, B u v = B v u)
    (v e : E) (hv : ‖v‖ = 1) (he : ‖e‖ = 1) : |B v e| ≤ M := by
  have hp : 4 * B v e = B (v+e) (v+e) - B (v-e) (v-e) := by
    simp only [map_add,map_sub,add_apply,sub_apply,hs e v]
    ring
  have hl := parallelogram_law_with_norm ℝ v e
  rw [hv,he] at hl
  have ht := (abs_sub ..).trans (add_le_add (diagonal B hd (v+e)) (diagonal B hd (v-e)))
  rw [← hp,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),← mul_add,hl] at ht
  linarith only [ht]

end Polarization

variable {V : Seed} {x : Ambient} {w : Sphere} {M : ℝ}
    (hs : ContMDiffAt ((𝓘(ℝ,Ambient)).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ V (x,w))
    (h : ArcBounds V w x M)

/-- A unit tangent vector determines the direction of the
great-circle jet at its own base point. -/
def direction (v : planeAt w) (hv : ‖v‖ = 1) : Direction w :=
  ⟨v.val,hv,by
    have he (a : Ambient) (ha : a ∈ planeAt w) : ⟪w.val,a⟫ = 0 := by
      rw [Angular.planeAt_eq,Submodule.mem_orthogonal_singleton_iff_inner_right] at ha
      exact ha
    exact he _ v.property⟩

theorem tangent_vector (v : planeAt w) (hv : ‖v‖ = 1) :
    (direction v hv).tangentVector = v := rfl

def form (V : Seed) (w : Sphere) (x : Ambient) : planeAt w →L[ℝ] planeAt w →L[ℝ] ℝ :=
  let Z : Ambient → ℝ := (fun z => V (x,z)) ∘ radial
  (fderiv ℝ (fderiv ℝ Z) w.val -
    (ContinuousLinearMap.compL ℝ Ambient Ambient ℝ (fderiv ℝ Z w.val)).comp
      (symbol w.val)).bilinearComp (planeAt w).subtypeL (planeAt w).subtypeL

theorem form_apply (v e : planeAt w) :
    form V w x v e = hessian V w x v e := rfl

include hs

theorem smooth_sphere :
    ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun z => V (x,z)) w :=
  hs.comp w (contMDiffAt_const.prodMk contMDiffAt_id)

theorem jets (d : Direction w) :
    jet V w d 1 x = AngularChain.d (fun z => V (x,z)) w d.tangentVector ∧
    jet V w d 2 x = hessian V w x d.tangentVector d.tangentVector := by
  have hh := d.round_jet (smooth_sphere hs)
  exact (ForcedStrip.Jet.of_smooth hh.smooth).eq hh .rfl

theorem symmetric (v e : planeAt w) :
    hessian V w x v e = hessian V w x e v := by
  have h₂ := (AngularChain.extension (smooth_sphere hs)).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  rw [hessian,AngularChain.H,AngularChain.H,h₂.isSymmSndFDerivAt (by simp) v.val e.val,
    symbol_apply,symbol_apply,real_inner_comm]

include h

theorem second (v e : planeAt w) (hv : ‖v‖ = 1) (he : ‖e‖ = 1) :
    |hessian V w x v e| ≤ M := by
  refine polarize (form V w x) ?_ (symmetric hs) v e hv he
  intro u hu
  rw [form_apply,← tangent_vector u hu,← (jets hs (direction u hu)).2]
  exact h.second _

end Curvature.Initial.SelectedRound
