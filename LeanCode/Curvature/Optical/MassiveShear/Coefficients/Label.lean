import Curvature.Optical.MassiveShear.Coefficients.Chart
import Curvature.Optical.MassiveShear.Coefficients.Gram

/-!
# Derivatives in the plane variable and the section connection

For `st:fd116-1:coefficients`. Along the labels `(v,y)` a derivative `∂_{y^i}` becomes
`C^j_i∂_{x_j}` before the pullback, and raises the order by one. The connection matrix of the
frame `E` in the direction `∂_{y^i}` is `γ(∂_iE_b+Γ_i(γ)E_b,E_a)` and has order `3/2`.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Space)
open AngularGeometry (innerForm)
open _root_.Curvature.Chart (Form koszul koszul_apply)
open Sharp (X)
open Sobolev (axis)

namespace Geometry

variable {S : ℝ} (G : Geometry S) (P : Patch) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of an array in the plane variable, at fixed time, level and angle. -/
def sy (u : ℝ × Space × X → F) (z : ℝ × Space × X) : X →L[ℝ] F := (sx u z).comp (G.columnA P z)

/-- The point with the coordinates `(v,y)` at a time and an angle. -/
def pointA (t v : ℝ) (ϑ : X) (y : X) : ℝ × Space × X := (t,G.invA P (t,(v,y),ϑ),ϑ)

variable {G}

section Derivative

variable (h : G.Exterior) (hc : G.Coordinates) {u : ℝ × Space × X → F} {s : ℝ}
include h hc

theorem Exterior.label (hu : Symbol (G.box P.toWindow) s u) :
    Symbol (G.box P.toWindow) (s+1) (G.sy P u) :=
  (hu.dx.clm_comp (h.columnA_zero P hc)).cast (add_zero _).symm

/-- The array `sy` is the derivative of the pulled back array. -/
theorem Exterior.label_deriv (hu : ContDiffOn ℝ ∞ u (G.box P.toWindow).dom) {t : ℝ}
    (ht : t ∈ Icc 0 S) (v : ℝ) {ϑ : X} (hϑ : ϑ ∈ P.W) (y : X) :
    HasFDerivAt (fun y => u (G.pointA P t v ϑ y)) (G.sy P u (G.pointA P t v ϑ y)) y :=
  HasFDerivAt.comp (g := fun w : ℝ × X => u (t,G.invA P (t,w,ϑ),ϑ)) (f := fun y => (v,y)) y
    (hc.pull_deriv P h hu ht (v,y) hϑ) (hasFDerivAt_prodMk_right v y)

omit hc h in
theorem point_mem {t : ℝ} (ht : t ∈ Icc 0 S) (v : ℝ) {ϑ : X} (hϑ : ϑ ∈ P.W) (y : X) :
    G.pointA P t v ϑ y ∈ (G.box P.toWindow).dom := ⟨ht,mem_univ _,hϑ⟩

/-- Pulled back arrays are smooth in the plane variable. -/
theorem Exterior.label_smooth (hu : ContDiffOn ℝ ∞ u (G.box P.toWindow).dom) {t : ℝ}
    (ht : t ∈ Icc 0 S) (v : ℝ) {ϑ : X} (hϑ : ϑ ∈ P.W) :
    ContDiff ℝ ∞ fun y => u (G.pointA P t v ϑ y) := by
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  have h₁ := Symbol.at_time hu ht (G.invA P (t,(v,y),ϑ)) hϑ
  have h₂ : ContDiffAt ℝ ∞ (fun y : X => (G.invA P (t,(v,y),ϑ),ϑ)) y :=
    ((hc.inv_at P h ht (v,y) hϑ).comp y
      ((contDiffAt_const.prodMk contDiffAt_id).prodMk contDiffAt_const)).prodMk contDiffAt_const
  exact ContDiffAt.comp (g := fun q => u (t,q)) (f := fun y : X => (G.invA P (t,(v,y),ϑ),ϑ)) y
    h₁ h₂

end Derivative

variable (G)

/-- The connection form `ω_{ab}` of the frame, as a covector in the plane variable. -/
def omegaA (a b : Fin 2) (z : ℝ × Space × X) : X →L[ℝ] ℝ :=
  ((G.gammaA P z).flip (G.frameA P a z)).comp (G.sy P (G.frameA P b) z) +
    ((koszulL X (G.sy P (G.gammaA P) z)).flip (G.frameA P b z)).flip (G.frameA P a z)

theorem omegaA_apply (a b : Fin 2) (z : ℝ × Space × X) (v : X) : G.omegaA P a b z v =
    G.gammaA P z (G.sy P (G.frameA P b) z v) (G.frameA P a z) +
      koszul (G.sy P (G.gammaA P) z) v (G.frameA P b z) (G.frameA P a z) := rfl

/-- The coefficient `ω_{10}(E_i)` of the rotation in a frame direction. -/
def spinA (i : Fin 2) (z : ℝ × Space × X) : ℝ := G.omegaA P 1 0 z (G.frameA P i z)

variable {G} (h : G.Exterior) (hc : G.Coordinates)
include h hc

theorem Exterior.frame_label (a : Fin 2) :
    Symbol (G.box P.toWindow) (3/2) (G.sy P (G.frameA P a)) := by
  refine ((h.label P hc (h.frameA_sub P hc a)).cast (s' := 3/2) (by norm_num)).congr
    fun z hz => ?_
  have h₁ := Symbol.hasFDerivAt_position (h.frameA_zero P hc a).smooth hz.1 z.2.1 hz.2.2
  have h₂ := Symbol.hasFDerivAt_position (h.frameA_sub P hc a).smooth hz.1 z.2.1 hz.2.2
  exact congrArg (·.comp (G.columnA P z)) ((h₁.sub_const (axis a)).unique h₂)

theorem Exterior.gamma_label : Symbol (G.box P.toWindow) (3/2) (G.sy P (G.gammaA P)) := by
  refine ((h.label P hc (h.gammaA_sub P hc)).cast (s' := 3/2) (by norm_num)).congr
    fun z hz => ?_
  have h₁ := Symbol.hasFDerivAt_position (h.gammaA_zero P hc).smooth hz.1 z.2.1 hz.2.2
  have h₂ := Symbol.hasFDerivAt_position (h.gammaA_sub P hc).smooth hz.1 z.2.1 hz.2.2
  exact congrArg (·.comp (G.columnA P z)) ((h₁.sub_const (innerForm X)).unique h₂)

/-- The section connection in the frame along `∂_{y^i}` has order `3/2`. -/
theorem Exterior.omegaA (a b : Fin 2) : Symbol (G.box P.toWindow) (3/2) (G.omegaA P a b) := by
  have h₁ := ((h.gammaA_zero P hc).flip.clm_apply (h.frameA_zero P hc a)).clm_comp
    (h.frame_label P hc b)
  have h₂ := ((((h.gamma_label P hc).post (koszulL X)).flip.clm_apply
    (h.frameA_zero P hc b)).flip.clm_apply (h.frameA_zero P hc a))
  exact (h₁.cast (by norm_num)).add (h₂.cast (by norm_num))

theorem Exterior.spinA (i : Fin 2) : Symbol (G.box P.toWindow) (3/2) (G.spinA P i) :=
  ((h.omegaA P hc 1 0).clm_apply (h.frameA_zero P hc i)).cast (by norm_num)

end Geometry
end Curvature.Optical.MassiveShear
