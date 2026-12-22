import Curvature.Optical.ClosedData.Second

/-!
# Smooth projection and metric of the closed screen

For `st:x3-098:closed-optical-data`, a smooth rank-two projector in
every chart realizes the screen up to both caps. The metric extended
by projection in both slots is smooth on exactly the same domain.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation Atlas Coarea
open Chart (Form Lin)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M) {χ : OpenPartialHomeomorph M E} {p : ℝ × M}

local notation "S" => 𝓘(ℝ,E)
local notation "D" => ℝ × E

/-- The ambient differential of the spatial product chart. -/
def linear (hχ : χ ∈ maximalAtlas S ∞ M) {x : M} (hx : x ∈ χ.source) :
    (ℝ × TangentSpace S x) ≃ₗ[ℝ] (ℝ × E) :=
  (LinearEquiv.refl ℝ ℝ).prodCongr (differential hχ hx).toLinearEquiv

theorem linear_T (hχ : χ ∈ maximalAtlas S ∞ M) (hx : p.2 ∈ χ.source) :
    linear hχ hx (d.T p) = d.TIn χ (coords χ p) := by
  rw [T,TIn,d.lapseIn_eq hx]
  exact Prod.ext rfl (map_zero (differential hχ hx))

theorem linear_V (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source) :
    linear hχ hx (d.V p) = (0,d.VIn χ (coords χ p)) := by
  rw [d.VIn_eq hχ hp hx]
  rfl

theorem linear_L (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source) :
    linear hχ hx (d.L p) = d.LIn χ (coords χ p) := by
  rw [L,map_add,d.linear_T hχ hx,d.linear_V hχ hp hx]
  simp [TIn,LIn]

theorem linear_B (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source) :
    linear hχ hx (d.B p) = d.BIn χ (coords χ p) := by
  rw [B,map_sub,d.linear_T hχ hx,d.linear_V hχ hp hx]
  simp [TIn,BIn]

private def projection {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (y : Form V × V × V) : Lin V V :=
  let R := ContinuousLinearMap.smulRightL ℝ V V
  ContinuousLinearMap.id ℝ _ + R (y.1 y.2.1) y.2.1 - R (y.1 y.2.2) y.2.2

private theorem projection_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ContDiff ℝ ∞ (projection (V := V)) := by
  let R : Lin (Lin V ℝ) (Lin V (Lin V V)) := ContinuousLinearMap.smulRightL ℝ V V
  have ht : ContDiff ℝ ∞ (fun y : Form V × V × V => R (y.1 y.2.1) y.2.1) :=
    (R.contDiff.comp (contDiff_fst.clm_apply contDiff_snd.fst)).clm_apply contDiff_snd.fst
  have hv : ContDiff ℝ ∞ (fun y : Form V × V × V => R (y.1 y.2.2) y.2.2) :=
    (R.contDiff.comp (contDiff_fst.clm_apply contDiff_snd.snd)).clm_apply contDiff_snd.snd
  exact ((contDiff_const (c := ContinuousLinearMap.id ℝ V)).add ht).sub hv

def projIn (χ : OpenPartialHomeomorph M E) (z : D) : Lin D D :=
  projection (d.metricIn χ z,d.TIn χ z,(0,d.VIn χ z))

theorem projIn_eq (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) (v : D) :
    d.projIn χ (coords χ p) v = (d.screenIn hχ hp hx).proj v := rfl

theorem proj_coordinates (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) (v : ℝ × TangentSpace S p.2) :
    linear hχ hx ((d.screen p hp).proj v) = d.projIn χ (coords χ p) (linear hχ hx v) := by
  have he (u) : d.flat p hp u v =
      d.metricIn χ (coords χ p) (linear hχ hx u) (linear hχ hx v) :=
    d.flat_coordinates hχ hp hx u v
  rw [Screen.proj_apply,screen]
  simp only [map_sub,map_add,map_smul,he,d.linear_T hχ hx,d.linear_V hχ hp hx]
  rfl

theorem projIn_ext (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source) :
    ExtendsAt ∞ (cylinder a c E) (coords χ p) (d.projIn χ) := by
  have hv := (d.VIn_ext hχ hp hx).smooth_comp
    (u := fun y => ((0:ℝ),y)) (mem hp.1.1) (contDiff_const.prodMk contDiff_id)
  exact ((d.metricIn_ext hχ hp.1 hx).pair
    ((d.TIn_ext hχ hp.1 hx).pair hv)).smooth_comp (mem hp.1.1) (projection_smooth (V := D))

def gammaIn (χ : OpenPartialHomeomorph M E) (z : D) : Form D :=
  (d.metricIn χ z).bilinearComp (d.projIn χ z) (d.projIn χ z)

theorem gammaIn_ext (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source) :
    ExtendsAt ∞ (cylinder a c E) (coords χ p) (d.gammaIn χ) := by
  let F : Lin (Form D) (Form D) :=
    (ContinuousLinearMap.flipₗᵢ ℝ D D ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have h : ContDiff ℝ ∞ (fun w : Form D × Lin D D => w.1.bilinearComp w.2 w.2) :=
    F.contDiff.comp ((F.contDiff.comp (contDiff_fst.clm_comp contDiff_snd)).clm_comp contDiff_snd)
  exact ((d.metricIn_ext hχ hp.1 hx).pair (d.projIn_ext hχ hp hx)).smooth_comp (mem hp.1.1) h

theorem gammaIn_pair (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) (u v : (d.screenIn hχ hp hx).plane) :
    d.gammaIn χ (coords χ p) u.val v.val = (d.screenIn hχ hp hx).gamma u v := by
  change d.metricIn χ (coords χ p) (d.projIn χ (coords χ p) u.val)
    (d.projIn χ (coords χ p) v.val) = _
  rw [d.projIn_eq hχ hp hx,d.projIn_eq hχ hp hx,Screen.proj_eq _ u.property,
    Screen.proj_eq _ v.property]
  rfl

end Curvature.Optical.ClosedData
