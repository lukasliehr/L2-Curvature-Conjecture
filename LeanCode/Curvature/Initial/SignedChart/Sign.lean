import Curvature.Initial.SelectedAngular.Basic
import Curvature.Optical.NormalData.Comparison

/-!
# Signed phases and the two tangent planes

The same ambient vector represents a tangent at opposite points.
The minus sign in the phase cancels the sign from differentiating
the antipodal map. Work with the ordinary radial extension only
in a neighbourhood of a unit vector.
-/

open Filter Metric Set Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SignedChart
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form)
open Optical (Dx PhaseSpace phaseMap)
open Optical.NormalData (Sign signed plus minus DifferentialBound ChartBounds)
open SelectedAngular (Seed globalSize)
open Bounds (Φ deviation)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "M" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))
variable {u : Seed} {g : Field} {b : ℝ} (hs : ContMDiff M 𝓘(ℝ,ℝ) ∞ u)

def argument (σ : Sign) (w : Sphere) := if σ.val = 1 then w else -w

@[simp] theorem argument_plus (w : Sphere) : argument plus w = w := if_pos rfl
@[simp] theorem argument_minus (w : Sphere) : argument minus w = -w :=
  if_neg (by norm_num [minus])

include hs in
theorem smooth (σ : Sign) : ContMDiff M 𝓘(ℝ,ℝ) ∞ (signed u σ) := by
  rcases Optical.NormalData.signs σ with rfl|rfl
  · rw [Optical.NormalData.signed_plus]
    exact hs
  rw [Optical.NormalData.signed_minus]
  have hn : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun w : Sphere => -w) := contMDiff_neg_sphere
  exact (hs.comp (contMDiff_fst.prodMk (hn.comp contMDiff_snd))).neg

open Coercivity (radial angularD)

theorem plane_neg (w : Sphere) : planeAt (-w) = planeAt w := by
  ext v
  rw [Angular.planeAt_eq,Angular.planeAt_eq,Submodule.mem_orthogonal_singleton_iff_inner_right,
    Submodule.mem_orthogonal_singleton_iff_inner_right]
  change ⟪-w.val,v⟫ = 0 ↔ _
  rw [inner_neg_left,neg_eq_zero]

theorem radial_neg {y : Ambient} (hy : y ≠ 0) : radial (-y) = -radial y := by
  apply Subtype.ext
  rw [radial,radial,dif_neg (neg_ne_zero.mpr hy),dif_neg hy]
  simp [smul_neg]

private theorem derivative_reflected {f : Sphere → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ f)
    (w : Sphere) :
    fderiv ℝ (Coercivity.ext (fun z => -f (-z))) w.val =
      fderiv ℝ (Coercivity.ext f) (-w).val := by
  have he : Coercivity.ext (fun z => -f (-z)) =ᶠ[𝓝 w.val]
      (fun y => -Coercivity.ext f (-y)) := by
    filter_upwards [continuousAt_id.eventually_ne (ne_zero_of_mem_unit_sphere w)]
      with y hy
    change y ≠ 0 at hy
    rw [Coercivity.ext,Coercivity.ext,radial_neg hy]
  have hd := (Coercivity.ext_smooth hf (-w) le_rfl).differentiableAt (by simp)
  have hc := hd.hasFDerivAt.comp (f := fun z : Ambient => -z) w.val
    (hasFDerivAt_id w.val).neg
  rw [he.fderiv_eq,fderiv_fun_neg]
  refine Eq.trans (congrArg Neg.neg hc.fderiv) ?_
  ext v
  simp

private theorem gradient_reflected {f : Sphere → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ f)
    (w : Sphere) :
    (Coercivity.gradient (fun z => -f (-z)) w).val = (Coercivity.gradient f (-w)).val := by
  let G : planeAt w := ⟨(Coercivity.gradient f (-w)).val,plane_neg w ▸ (Coercivity.gradient f (-w)).property⟩
  suffices hh : Coercivity.gradient (fun z => -f (-z)) w = G from congrArg Subtype.val hh
  apply ext_inner_right ℝ
  intro v
  let v' : planeAt (-w) := ⟨v.val,(plane_neg w).symm ▸ v.property⟩
  change _ = ⟪Coercivity.gradient f (-w),v'⟫
  rw [Coercivity.gradient_pair,Coercivity.gradient_pair,angularD,angularD,derivative_reflected hf]
  rfl

include hs in
theorem reflected (σ : Sign) (w : Sphere) (x : Ambient) :
    Φ (signed u σ) w x = Φ u (argument σ w) x := by
  rcases Optical.NormalData.signs σ with rfl|rfl
  · rw [argument_plus,Optical.NormalData.signed_plus]
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun z => u (x,z)) :=
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  rw [argument_minus,Optical.NormalData.signed_minus,Φ,Φ]
  change -u (x,-w) • w.val + (Coercivity.gradient (fun z => -u (x,-z)) w).val =
    u (x,-w) • (-w.val) + _
  rw [gradient_reflected hf,neg_smul,smul_neg]

end Curvature.Initial.SignedChart
