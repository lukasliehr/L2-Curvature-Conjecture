import Curvature.Optical.Bootstrap.Joint.Mass.Tensors

/-!
# Transport of the mass in the joint system

For `st:fd112-2:mass` read the first entry of the curvature
datum and the full weighted torsion gradient. The first four
products are linear in the unknowns or differentiated data.
The last five use the quadratic inputs of step 3.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint.Mass

open Sharp (X Cutoff slab openSlab)
open Sharp.Frame (ListSpace)
open Heat (Profiles)
open Sobolev (Gradient)
open Integrated (term)
open GraphPair (scalarDatum)
open NormalFoliation

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {z : PlaneEvent}

local notation "H" => A.setting.list A.H
local notation "n" => A.setting.n
local notation "τ" => A.tau
local notation "gζ" => Resolvent.gradient A (A.setting.list A.setting.zeta)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def product : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ

theorem product_apply (a b : ℝ) : product a b = a * b := rfl

def rhs (w : PlaneEvent → ListSpace 1) (m : PlaneEvent → ℝ)
    (g : PlaneEvent → Gradient 2 (ListSpace 1)) (R : PlaneEvent → X) :=
  -term product (n * τ) m + (2:ℝ) • term (innerSL ℝ) (n • zetaDiff A) w -
    (4:ℝ) • term pairGrad H g - (2:ℝ) • term pairRho τ R +
    (4:ℝ) • term pairGrad H (dnZeta A) - (4:ℝ) • term pairGrad (n • H) (zetaSquare A) +
    term (innerSL ℝ) (n • H) (tauBarH A) + term product (n * τ) (hatPair A) -
    term product (n * τ) (quadratic A)

theorem weightedRho_eq (hz : z ∈ openSlab s) : A.weightedRho z = scalarDatum A z 0 := by
  rw [SmallFace.weightedRho,dif_pos hz]
  exact congrArg (n z * ·) (A.setting.rho_interior hz.1)

theorem pointwise (hz : z ∈ openSlab s)
    (hg : ∀ i j : Fin 2, A.weightedGradient z ![i,j] = gζ z i ![j]) :
    A.massRhs A.weightedRho A.weightedGradient z =
      rhs A (A.setting.list A.w) A.mass gζ (scalarDatum A) z := by
  rw [SmallFace.massRhs,dif_pos hz]
  dsimp only
  let f := A.setting.d.interior
  let q := A.setting.point z hz.1
  change -n z * τ z * A.mass z + 2*n z*f.screen.pair (f.zetaBar - f.zeta) (f.screen.dP f.tau) q -
    4*A.shearPair z (A.weightedGradient z) - 2*τ z*A.weightedRho z +
    4*f.screen.pair f.chiHat f.lapseTorsion q - 4*n z*f.screen.pair f.chiHat f.torsionSquare q +
    n z*f.tauBar q*f.screenNorm f.chiHat q^2 + n z*τ z*f.screen.pair f.chiHat f.chiBarHat q -
    n z*τ z*f.quadratic q = _
  dsimp only [f,q]
  rw [zetaDiff_pair A hz,shearPair_eq A hg,weightedRho_eq A hz,dnZeta_eq A hz,
    zetaSquare_eq A hz,A.setting.tauBar_open hz.1,shear_sq A hz,hatPair_eq A hz,quadratic_eq A hz]
  have hi {r : ℕ} (u v : ListSpace r) :
      ⟪u,v⟫_ℝ = (innerSL ℝ : ListSpace r →L[ℝ] ListSpace r →L[ℝ] ℝ) u v := rfl
  simp only [rhs,tauBarH,term,Pi.neg_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,
    Pi.smul_apply,Pi.smul_apply',product_apply,pairRho_apply,scale_apply,smul_eq_mul,
    hi,map_smul,smul_apply,SmallFace.tauBar]
  ring

theorem equation :
    Hodge.WeakTime s A.mass (rhs A (A.setting.list A.w) A.mass gζ (scalarDatum A)) := by
  refine Sobolev.HasWeakDeriv.congr A.mass_weak EventuallyEq.rfl ?_
  have hg := Torsion.weighted_gradient_ae A
  rw [Sharp.slab_open] at hg
  filter_upwards [ae_restrict_mem (openSlab s).isOpen.measurableSet,hg] with x hx h
    using pointwise A hx h

end Curvature.Optical.Bootstrap.Joint.Mass
