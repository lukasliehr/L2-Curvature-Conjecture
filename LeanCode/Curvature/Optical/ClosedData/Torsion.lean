import Curvature.Optical.ClosedData.Forms
import Curvature.Optical.ClosedData.Extensions

/-!
# Differentiating the lapse and the optical normalization on the screen

For `st:x3-098:closed-optical-data`, a projected argument is spatial, so
the first derivative of a scalar is the derivative on the spatial leaf,
including when the base point belongs to a time cap.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation Atlas Coarea
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M) {χ : OpenPartialHomeomorph M E} {p : ℝ × M}

local notation "S" => 𝓘(ℝ,E)
local notation "D" => ℝ × E

def dP (f : ℝ × M → ℝ) (p : ℝ × M) (hp : p ∈ d.domain) : Tensor (Tangent E p) 0 1 :=
  (oneFormEquiv _).symm (((mvfderiv S (fun x => f (p.1,x)) p.2).toLinearMap.comp
    (LinearMap.snd ℝ ℝ _)).comp (d.screen p hp).proj)

def v := d.dP (Real.log ∘ d.ambient.n)
def logB := d.dP (Real.log ∘ d.b)

def kappaBar (p : ℝ × M) (hp : p ∈ d.domain) := d.kappa p hp - d.v p hp
def zeta (p : ℝ × M) (hp : p ∈ d.domain) := d.kappa p hp + d.logB p hp
def zetaBar (p : ℝ × M) (hp : p ∈ d.domain) := -d.kappaBar p hp
def xi (p : ℝ × M) (hp : p ∈ d.domain) := d.kappa p hp + d.v p hp - d.zeta p hp

def delta (p : ℝ × M) := d.k p (d.V p).2 (d.V p).2
def q (p : ℝ × M) := mvfderiv S (fun x => Real.log (d.ambient.n (p.1,x))) p.2 (d.V p).2
def defect := d.delta - d.q
def nu := d.delta + d.q

theorem dP_apply (f : ℝ × M → ℝ) (hp : p ∈ d.domain) (u : Tangent E p) :
    oneFormEquiv _ (d.dP f p hp) u =
      mvfderiv S (fun x => f (p.1,x)) p.2 ((d.screen p hp).proj u).2 := by
  rw [dP,LinearEquiv.apply_symm_apply]
  rfl

theorem spatial_scalar (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) {f : ℝ × M → ℝ} {g : D → ℝ}
    (hg : ExtendsAt ∞ (cylinder a c E) (coords χ p) g)
    (he : ∀ q ∈ d.domain, q.2 ∈ χ.source → g (coords χ q) = f q)
    (u : TangentSpace S p.2) :
    mvfderiv S (fun x => f (p.1,x)) p.2 u =
      fderivWithin ℝ g (cylinder a c E) (coords χ p) (0,differential hχ hx u) := by
  have hh := slice_fderiv (z := coords χ p) hp.1.1
    ((hg.regular (mem hp.1.1)).differentiableWithinAt (by simp))
  have hv : (fun x => f (p.1,x)) =ᶠ[𝓝 p.2] (fun y => g (p.1,y)) ∘ χ := by
    have ho := d.isOpen.preimage (continuous_const.prodMk continuous_id :
      Continuous (fun x => (p.1,x)))
    filter_upwards [ho.mem_nhds hp.2,χ.open_source.mem_nhds hx] with y hy hy'
    exact (he (p.1,y) ⟨mem hp.1.1,hy⟩ hy').symm
  change HasFDerivAt (fun y => g (p.1,y)) _ (χ p.2) at hh
  have h := hv.mfderiv_eq (I := S) (I' := 𝓘(ℝ,ℝ))
  rw [mfderiv_comp p.2 (f := χ)  hh.differentiableAt.mdifferentiableAt
    ((contMDiffAt_of_mem_maximalAtlas hχ hx).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv,hh.fderiv] at h
  exact DFunLike.congr_fun h u

theorem dP_coordinates (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) {f : ℝ × M → ℝ} {g : D → ℝ}
    (hg : ExtendsAt ∞ (cylinder a c E) (coords χ p) g)
    (he : ∀ q ∈ d.domain, q.2 ∈ χ.source → g (coords χ q) = f q) (u : Tangent E p) :
    oneFormEquiv _ (d.dP f p hp) u = d.dPIn χ g (coords χ p) (linear hχ hx u) := by
  have ht := ((d.screen_iff hp _).mp ((d.screen_valid hp).proj_mem u)).1
  rw [d.dP_apply,d.spatial_scalar hχ hp hx hg he,dPIn,ContinuousLinearMap.comp_apply,
    ← d.proj_coordinates hχ hp hx]
  exact congrArg (fderivWithin ℝ g (cylinder a c E) (coords χ p)) (Prod.ext ht.symm rfl)

theorem v_coordinates (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) (u : Tangent E p) :
    oneFormEquiv _ (d.v p hp) u = d.vIn χ (coords χ p) (linear hχ hx u) :=
  d.dP_coordinates hχ hp hx (d.log_n_ext hχ hp hx)
    (fun _ _ h => congrArg Real.log (d.lapseIn_eq h)) u

theorem logB_coordinates (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) (u : Tangent E p) :
    oneFormEquiv _ (d.logB p hp) u =
      d.dPIn χ (Real.log ∘ d.bIn χ) (coords χ p) (linear hχ hx u) :=
  d.dP_coordinates hχ hp hx (d.log_b_ext hχ hp hx)
    (fun _ h h' => congrArg Real.log (d.bIn_eq hχ h h')) u

theorem kappaBar_coordinates (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) (u : Tangent E p) :
    oneFormEquiv _ (d.kappaBar p hp) u = d.kappaBarIn χ (coords χ p) (linear hχ hx u) := by
  rw [kappaBar,map_sub,LinearMap.sub_apply,d.kappa_coordinates hχ hp hx,d.v_coordinates hχ hp hx]
  rfl

theorem zeta_coordinates (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) (u : Tangent E p) :
    oneFormEquiv _ (d.zeta p hp) u = d.zetaIn χ (coords χ p) (linear hχ hx u) := by
  rw [zeta,map_add,LinearMap.add_apply,d.kappa_coordinates hχ hp hx,d.logB_coordinates hχ hp hx]
  rfl

theorem d_coordinates (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) : d.defect p = d.dIn χ (coords χ p) := by
  rw [defect,Pi.sub_apply,delta,d.k_coordinates hχ hp.1 hx,q,d.dIn_apply,
    d.spatial_scalar hχ hp hx (f := fun r => Real.log (d.ambient.n r)) (d.log_n_ext hχ hp hx)
      (fun _ _ h => congrArg Real.log (d.lapseIn_eq h)),d.VIn_eq hχ hp hx]
  rfl

end Curvature.Optical.ClosedData
