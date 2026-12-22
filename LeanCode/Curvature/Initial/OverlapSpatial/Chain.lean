import Curvature.Initial.OverlapSpatial.Test

/-!
# Mixed chain rule for the coefficient arguments

Differentiating a coefficient at the graph has one explicit derivative
plus terms containing a derivative of the height or the slope. Retain the
letter of differentiation so that every term has the correct time count.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.OverlapSpatial
open Parabolic.Interior (Event Q D Elliptic)
open Parabolic.Interior.Mixed (Letter Word jet clocks order)
open Parabolic.Graph (Field Ambient Label Plane)
open SpatialRemainders (Graph Coef Source MatrixCoef matrixLength entry length flag
  direction Y B P der Index)
open OverlapCylinder (ℓ ell_pos)
open Sobolev (directional)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {M K L η r R : ℝ} {Λ : ℕ → ℝ} {m n : ℕ}

open Parabolic.Interior.Mixed (jet_append first_eq post smooth)
open Parabolic.Interior (D_smooth)
open Sobolev (axis)

namespace Chain
variable (p : Graph) {x : Event} {f : Coef}

theorem graph_derivative (hx : x ∈ p.Ω) (i : Letter) :
    fderiv ℝ p.graph x (Parabolic.Interior.Mixed.direction i) =
      direct i + jet [i] p.r x • B + ∑ a, jet [i,some a] p.r x • P a := by
  let v := Parabolic.Interior.Mixed.direction i
  have hh := (p.smooth.contDiffAt (p.opened.mem_nhds hx)).differentiableAt (by simp)
  have hc := D_smooth p.opened p.smooth
  have hk := (hc.contDiffAt (p.opened.mem_nhds hx)).differentiableAt (by simp)
  have he := (hasFDerivAt_id x).prodMk (hh.hasFDerivAt.prodMk hk.hasFDerivAt)
  have hs : fderiv ℝ (D p.r) x v = ∑ a, jet [i,some a] p.r x • axis a := by
    rw [← Sobolev.sum_coord_axis (fderiv ℝ (D p.r) x v)]
    refine Finset.sum_congr rfl fun a _ => congrArg (· • axis a) ?_
    let T : Plane →L[ℝ] ℝ := EuclideanSpace.proj a
    have hu : EqOn (T ∘ D p.r) (jet [some a] p.r) p.Ω :=
      fun _ hy => first_eq p.opened p.smooth hy a
    exact (post T p.opened hc [i] hx).symm.trans (Parabolic.Interior.Mixed.congr p.opened hu [i] hx)
  refine (DFunLike.congr_fun he.fderiv v).trans ?_
  change (v,jet [i] p.r x,fderiv ℝ (D p.r) x v) = _
  rw [hs,Fin.sum_univ_two,Fin.sum_univ_two]
  cases i <;> simp [v,Parabolic.Interior.Mixed.direction,direct,direction,Y,B,P,
    Prod.mk_add_mk,Prod.smul_mk]

theorem chain (hf : ContDiffOn ℝ ∞ f p.O) (i : Letter) :
    EqOn (jet [i] (p.eval f)) (fun y =>
      p.eval (der (direct i) f) y + p.eval (der B f) y * jet [i] p.r y +
      ∑ a, p.eval (der (P a) f) y * jet [i,some a] p.r y) p.Ω := by
  intro x hx
  change fderiv ℝ (f ∘ p.graph) x (Parabolic.Interior.Mixed.direction i) = _
  have hfg : DifferentiableAt ℝ f (p.graph x) :=
    (hf.contDiffAt (p.target.mem_nhds (p.into x hx))).differentiableAt (by simp)
  rw [fderiv_comp x hfg
    ((p.graph_smooth.contDiffAt (p.opened.mem_nhds hx)).differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,graph_derivative p hx]
  simp only [map_add,map_smul,map_sum,smul_eq_mul,Graph.eval,der,Function.comp_apply,mul_comm]

theorem expanded (hf : ContDiffOn ℝ ∞ f p.O) (hx : x ∈ p.Ω) (l : Word) (i : Letter) :
    jet (l++[i]) (p.eval f) x =
      jet l (p.eval (der (direct i) f)) x +
      jet l (fun y => p.eval (der B f) y * jet [i] p.r y) x +
      ∑ a, jet l (fun y => p.eval (der (P a) f) y * jet [i,some a] p.r y) x := by
  have hs (a) := p.eval_smooth (p.der_smooth hf a)
  have hu (a) := (hs (P a)).mul (smooth p.opened p.smooth [i,some a])
  rw [jet_append,Parabolic.Interior.Mixed.congr p.opened (chain p hf i) l hx,
    Parabolic.Interior.Mixed.add p.opened
      ((hs _).add ((hs _).mul (smooth p.opened p.smooth _))) (ContDiffOn.sum fun a _ => hu a) l hx]
  dsimp only
  rw [Parabolic.Interior.Mixed.add p.opened (hs _) ((hs _).mul (smooth p.opened p.smooth _)) l hx,
    Parabolic.Interior.Mixed.sum (fun a y => p.eval (der (P a) f) y * jet [i,some a] p.r y) p.opened hu l hx]

end Chain

end Curvature.Initial.OverlapSpatial
