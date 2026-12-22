import Curvature.Optical.Negative.Rows.Gauss
import Curvature.Optical.Negative.Bianchi.Fields

/-!
# Curvature and curl in the ordinary screen equations

For `st:first-optical:fixed-ordinary:rows` use the intrinsic scalar
curvature on the actual section through the optical point. The skew
part of the incoming equation gives the signed exterior derivative
on any pair of screen vectors.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Negative
open NormalFoliation
open Tensor (oneFormEquiv)

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) (o : f.Oriented) {p : I × M} (b : Basis ι ℝ (ℝ × E))

local notation "A" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

/-- The nonempty section through p. Its real label for u = −U is −U(p). -/
def cutPoint (hp : p ∈ O) : (f.cutLevel p.1).level (-f.U p) := ⟨p.2,hp,rfl⟩

def gaussCurvature (hp : p ∈ O) : ℝ :=
  letI := ((f.cutLevel p.1).embedded (-f.U p)).charted
  letI := ((f.cutLevel p.1).embedded (-f.U p)).manifold
  ((f.cutLevel p.1).riemannian (-f.U p)).scalar (f.cutPoint hp) / 2

theorem shear_contraction (hp : p ∈ O) :
    f.screen.pair f.chi f.chiBar p =
      f.screen.pair f.chiHat f.chiBarHat p + f.tau p * f.tauBar p / 2 := by
  letI := tangent_finite A p
  obtain ⟨e,he⟩ := f.screenBasis hp
  have hh (i j) : bilinear (f.chiBarHat p) (e i) (e j) =
      bilinear (f.chiBar p) (e i) (e j) - (f.tauBar p / 2) * (f.screen.fibre p).gamma (e i) (e j) :=
    f.screen.traceFree_apply f.dimension_four _ _ _
  have hg (i j) : (f.screen.fibre p).gamma (e i) (e j) = if i = j then 1 else 0 := he i j
  rw [f.screen.pair_sum hp he, f.screen.pair_sum hp he]
  simp only [f.chiHat_apply hp, hh, hg, (f.traces hp he).1, (f.traces hp he).2,
    Fin.sum_univ_two]
  norm_num
  ring

include o in
theorem gauss_row (hp : p ∈ O) :
    f.gaussCurvature hp = -f.rho p - f.tau p * f.tauBar p / 4 +
      f.screen.pair f.chiHat f.chiBarHat p / 2 := by
  letI := ((f.cutLevel p.1).embedded (-f.U p)).charted
  letI := ((f.cutLevel p.1).embedded (-f.U p)).manifold
  let q := f.cutPoint hp
  let K : f.Cut p.1 (-f.U p) := ⟨o,⟨q.val,q.property⟩⟩
  obtain ⟨e,he⟩ := K.basis q
  have hg : f.gaussCurvature hp = (f.cutLevel p.1).K q e := by
    unfold gaussCurvature
    rw [((f.cutLevel p.1).riemannian (-f.U p)).scalar_two e he.1]
    exact mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)
  have hc : -f.rho p = (f.cutLevel p.1).K q e +
      (f.tau p * f.tauBar p - f.screen.pair f.chi f.chiBar p) / 2 :=
    K.gauss_open q he
  rw [f.shear_contraction hp] at hc
  linarith only [hg,hc]

/-- The unnormalized alternating difference d_P ζ. -/
def exteriorZeta (x y : (f.screen.fibre p).plane) : ℝ :=
  letI := tangent_finite A p
  bilinear (f.torsionGradient b p) x y - bilinear (f.torsionGradient b p) y x

theorem curl_row (hp : p ∈ O) {e : Basis (Fin 2) ℝ (f.screen.fibre p).plane}
    (he : Observer.OrthoFrame (f.screen.fibre p).gamma e)
    (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    2 * f.exteriorZeta b x y =
      2 * Contraction.area (f.screen.fibre p) (o.fibre p) x y * f.sigmaField o p +
      (∑ j, bilinear (f.chi p) y (e j) * bilinear (f.chiBar p) x (e j)) -
      (∑ j, bilinear (f.chi p) x (e j) * bilinear (f.chiBar p) y (e j)) := by
  letI := tangent_finite A p
  have h₁ := f.incoming_oriented b hp (o.fibre p) he x y
  have h₂ := f.incoming_oriented b hp (o.fibre p) he y x
  have hs : (f.screen.fibre p).gamma y x = (f.screen.fibre p).gamma x y :=
    (f.screen.validAt hp).symm _ _
  have h (u v : (f.screen.fibre p).plane) :
      (∑ j, bilinear (f.chiBar p) u (e j) * bilinear (f.chi p) (e j) v) =
      ∑ j, bilinear (f.chi p) v (e j) * bilinear (f.chiBar p) u (e j) := by
    exact Finset.sum_congr rfl fun j _ => by rw [f.phase.chi_symm hp (e j) v,mul_comm]
  rw [h] at h₁
  rw [h, f.B_chi_symm b hp y x, f.phase.chi_symm hp y x, hs, Contraction.area_skew _ _ y x] at h₂
  rw [exteriorZeta,sigmaField]
  linarith only [h₁,h₂]

end Curvature.Optical.Negative
