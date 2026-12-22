import Curvature.Optical.BoundaryOptics.Phase

/-!
# Ambient connection at the initial boundary

For `st:fd096-3:boundary-optics`, raise the Koszul expression obtained
from the full within derivative on the closed slab. These are precisely
the coefficients of any local smooth metric representative at the cap.
-/

open Filter Set Manifold IsManifold Module Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.BoundaryOptics

open NormalFoliation Coarea ClosedData Atlas
open Chart (Form Lin)

variable {c : ℝ} {p : Interior c} {z : Z}

local notation "A" => 𝓘(ℝ,Z)
local notation "S" => 𝓘(ℝ,X)
local notation "ι" => ClosedData.includeInterior
local notation "ξ" => OpenPartialHomeomorph.refl X

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

theorem scalar_chart (H : BilinearField S X) (x : X) :
    coefficients ξ H x = (H x : Form X) := by
  ext u v
  change H x (mfderiv S S id x u) (mfderiv S S id x v) = _
  rw [mfderiv_id]
  rfl

theorem box_id (t : times 0 c) (hp : p ∈ (box t ξ).source) (v : TangentSpace A p) :
    differential (box_atlas t identity_atlas) hp v = (v : Z) := by
  rw [box_deriv t identity_atlas, differential_apply]
  change ((v : Z).1, mfderiv S S id p.2 (v : Z).2) = _
  rw [mfderiv_id]
  rfl

namespace Input

variable (d : Input c)

def G (z : Z) := productForm (d.a.n z) (spatial d.a z)

def Γ (z : Z) : Lin Z (Lin Z Z) :=
  (ContinuousLinearMap.compL ℝ Z (Lin Z ℝ) Z
    (d.G z).inverse).comp (Chart.koszul (fderivWithin ℝ d.G (slab c) z))

def cov (Y : Z → Z) (z : Z) : Lin Z Z :=
  fderivWithin ℝ Y (slab c) z + (d.Γ z).flip (Y z)

def second (Y : Z → Z) (z : Z) : Form X :=
  (d.G z).bilinearComp ((d.cov Y z).comp (spaceL X)) (spaceL X)

def k : Z → Form X := -d.second d.T

theorem G_ext (hz : z ∈ slab c) : ExtendsAt ∞ (slab c) z d.G := by
  obtain ⟨n,U,ho,hu,hn,en⟩ := d.n_ext z hz
  obtain ⟨h,V,hv,hw,hh,eh⟩ := d.h_ext z hz
  refine ⟨_,U ∩ V,ho.inter hv,⟨hu,hw⟩,productForm_smooth (hn.mono inter_subset_left)
    (hh.mono inter_subset_right),?_⟩
  intro y hy
  exact congrArg₂ productForm (en ⟨hy.1,hy.2.1⟩) (eh ⟨hy.1,hy.2.2⟩)

theorem G_inv (hz : z ∈ slab c) : (d.G z).IsInvertible :=
  productForm_invertible (d.positive z hz) ((d.metric z.1 hz.1).positive z.2)

theorem Γ_representative {W : Set Z} {g : Z → Form Z}
    (ho : IsOpen W) (hz : z ∈ slab c ∩ W)
    (hg : ContDiffOn ℝ ∞ g W) (he : EqOn g d.G (slab c ∩ W)) :
    d.Γ z = Chart.christoffel g z := by
  have hv : g =ᶠ[𝓝[slab c] z] d.G := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz.2)]
      with y h₁ h₂ using he ⟨h₁,h₂⟩
  rw [Γ, ← hv.fderivWithin_eq (he hz), fderivWithin_eq_fderiv (unique d.pos z hz.1)
    ((hg.contDiffAt (ho.mem_nhds hz.2)).differentiableAt (by simp)), ← he hz]
  rfl

theorem G_extension (hz : z ∈ slab c) :
    ∃ (W : Set Z) (g : Z → Form Z), z ∈ W ∧ Chart.IsMetricOn g W ∧ EqOn g d.G (slab c ∩ W) := by
  obtain ⟨g,U,ho,hu,hg,he⟩ := d.G_ext hz
  have hs (y : Z) (hy : y ∈ slab c ∩ U) (v w : Z) : g y v w = g y w v := by
    rw [he hy, G, productForm_apply, productForm_apply, mul_right_comm]
    exact congrArg (_ + ·) ((d.metric y.1 hy.1.1).symm y.2 _ _)
  have hi : (g z).IsInvertible := by rw [he ⟨hz,hu⟩]; exact d.G_inv hz
  obtain ⟨W,F,hw,hsub,hF,ha,_⟩ :=
    Chart.exists_metric_extension ho (show z ∈ slab c ∩ U from ⟨hz,hu⟩) hg hs hi
  exact ⟨W,F,hw,hF,fun _ hy => (ha hy).trans (he ⟨hy.1,hsub hy.2⟩)⟩

theorem Γ_ext (hz : z ∈ slab c) : ExtendsAt ∞ (slab c) z d.Γ := by
  obtain ⟨W,g,hw,hg,he⟩ := d.G_extension hz
  exact ⟨_,W,hg.isOpen,hw,hg.smooth_christoffel,
    fun _ hy => (d.Γ_representative hg.isOpen hy hg.smooth he).symm⟩

theorem cov_ext {Y : Z → Z} (hz : z ∈ slab c) (hY : ExtendsAt ∞ (slab c) z Y) :
    ExtendsAt ∞ (slab c) z (d.cov Y) := by
  let P : Lin (Lin Z (Lin Z Z)) (Lin Z (Lin Z Z)) :=
    (ContinuousLinearMap.flipₗᵢ ℝ Z Z Z).toContinuousLinearEquiv.toContinuousLinearMap
  exact (hY.derivative (unique d.pos)).add
    (((d.Γ_ext hz).smooth_comp hz P.contDiff).clm_apply hY hz) hz

theorem second_ext {Y : Z → Z} (hz : z ∈ slab c) (hY : ExtendsAt ∞ (slab c) z Y) :
    ExtendsAt ∞ (slab c) z (d.second Y) := by
  have h : ExtendsAt ∞ (slab c) z (fun _ => spaceL X) :=
    ⟨_,univ,isOpen_univ,mem_univ _,contDiffOn_const,fun _ _ => rfl⟩
  exact (d.G_ext hz).bilinearComp ((d.cov_ext hz hY).clm_comp h hz) h hz

theorem T_ext (hz : z ∈ slab c) : ExtendsAt ∞ (slab c) z d.T :=
  ((d.n_ext z hz).inv hz (d.positive z hz).ne').smooth_comp (u := fun r : ℝ => r • time X)
    hz (contDiff_id.smul contDiff_const)

theorem spaceN_ext (hz : z ∈ slab c) (hr : d.regular z) :
    ExtendsAt ∞ (slab c) z (fun w => space (d.N w)) :=
  (d.N_ext hz hr).smooth_comp hz (spaceL X).contDiff

theorem L_ext (hz : z ∈ slab c) (hr : d.regular z) : ExtendsAt ∞ (slab c) z d.L :=
  (d.T_ext hz).add (d.spaceN_ext hz hr) hz

theorem k_ext (hz : z ∈ slab c) : ExtendsAt ∞ (slab c) z d.k :=
  (d.second_ext hz (d.T_ext hz)).neg hz

theorem G_box (t : times 0 c) (hz : z ∈ (box t ξ).target) :
    coefficients (box t ξ) d.a.metric z = d.G z := by
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [d.a.box_formula t identity_atlas hz, G, productForm_apply, Data.spatialIn, scalar_chart]
  rfl

theorem cov_interior {Y : TangentField Z (Interior c)} {y : Z → Z}
    (hY : MDifferentiableAt A (A).tangent (T% Y) p)
    (he : ∀ q : Interior c, Y q = y (ι q)) (v : Z) :
    d.cov y (ι p) v = d.a.smooth.vectorDerivative Y p v := by
  let χ := box p.1 ξ
  have hb := in_box p
  have hc := box_atlas p.1 identity_atlas
  have hh : vectorCoords χ Y =ᶠ[𝓝 (ι p)] y := by
    filter_upwards [χ.open_target.mem_nhds (χ.map_source hb)] with x hx
    obtain ⟨q,hq,rfl⟩ := χ.surjOn hx
    rw [vectorCoords_apply hc hq, box_id]
    exact he q
  have hΓ := d.Γ_representative χ.open_target
    (show ι p ∈ slab c ∩ χ.target from ⟨included p,χ.map_source hb⟩)
    (d.a.smooth.chart_metric hc).smooth (fun _ hz => d.G_box _ hz.2)
  have hv := d.a.smooth.vectorDerivative_inChart hc hb hY v
  rw [box_linear, box_linear, box_linear, he] at hv
  change _ = fderiv ℝ (vectorCoords χ Y) (ι p) v +
    Chart.christoffel (coefficients χ d.a.metric) (ι p) v (y (ι p)) at hv
  rw [hv, hh.fderiv_eq, cov, fderivWithin_of_mem_nhds (around p), hΓ]
  rfl

theorem k_interior (p : Interior c) (u v : X) :
    d.k (ι p) u v = d.a.second p.1 p.2 u v := by
  rw [d.a.second_apply]
  change -d.G (ι p) (d.cov d.T (ι p) (space u)) (space v) = _
  rw [d.cov_interior (d.a.T_smooth.mdifferentiable (by simp) p) d.T_interior]
  rfl

end Input
end Curvature.Optical.BoundaryOptics
