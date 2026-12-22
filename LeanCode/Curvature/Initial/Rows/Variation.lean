import Curvature.Initial.Rows.Coordinates
import Curvature.Initial.ScaledDirections

/-!
# First fields from differentiation of a direction

Lemma `st:fd084-1:scalar-rows`. All covariant derivatives here are
taken before writing components, including those of the scaled
normal difference. Its derivative never uses a bare inverse distance.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Rows
open Parabolic.Graph (Ambient)
open RicciCoordinates (axis)
open Side Kind

def derivative (s : Side) (f : Family ℝ) : RealValue :=
  fun p => fderiv ℝ (f p.toInput) p.x (p.direction s p.x)

def covariant (s : Side) (v : Family Ambient) : Vector :=
  fun p => p.M.nabla (v p.toInput) p.x (p.direction s p.x)

theorem V1.congr {v w : Vector} (h : V1 v) (he : ∀ p, v p = w p) : V1 w :=
  funext he ▸ h

theorem V1.normal (s t : Side) : V1 (covariant s fun a => (a.phase t).N) := by
  refine ((B1.form t false |>.raise (.direction s)).add
    ((V1.alpha t).scale ((V0.direction s).dot (.N t)))).congr fun p => ?_
  exact ((p.phase t).nabla_normal p.mem.1 _).symm

theorem V1.R (s : Side) : V1 (covariant s fun a => a.D.R a.d) := by
  have hh (t) := (V1.alpha t).scale (.var .H)
  cases s
  · exact ((B1.diff.raise (.direction left)).neg.sub (hh right)).congr fun p => by
      simp only [covariant,Input.direction,Input.phase,Variable.eval,p.D.nabla_R_U₁ p.pos p.mem]
  · exact ((B1.diff.raise (.direction right)).neg.add (hh left)).congr fun p => by
      simp only [covariant,Input.direction,Input.phase,Variable.eval,p.D.nabla_R_U₂ p.pos p.mem]

theorem Geo.deriv_S (s : Side) : Geo (derivative s fun a => a.D.S a.d) :=
  (V0.R.dot_first (V1.R s)).congr fun p => (p.D.deriv_S p.pos p.mem _).symm

theorem Geo.deriv_s (s : Side) : Geo (derivative s fun a => a.D.s) :=
  ((deriv_S s).left (Coeff.var .d).square).neg.congr fun p => (p.D.deriv_s p.pos p.mem _).symm

theorem Geo.deriv_H (s : Side) : Geo (derivative s fun a => a.D.H a.d) :=
  (((deriv_S s).left ((Coeff.const 1).add (.var .s))).add
    ((deriv_s s).left (.var .S))).congr fun p => (p.D.deriv_H p.pos p.mem _).symm

theorem Geo.deriv_invH (s : Side) : Geo (derivative s fun a x => (a.D.H a.d x)⁻¹) :=
  ((deriv_H s).left (Coeff.var .invH).square.neg).congr fun p =>
    (p.D.deriv_H_inv p.pos p.mem _).symm

theorem V1.direction (s t : Side) : V1 (covariant s fun a => a.direction t) := by
  have hh (u) := ((V0.N u).scale ((Geo.deriv_S s).left (.var .d))).add
    ((V1.normal s u).scale ((Coeff.var .d).mul (.var .S)))
  cases t
  · exact ((hh left).sub (V1.R s)).congr fun p => (p.D.nabla_U₁ p.pos p.mem _).symm
  · exact ((V1.R s).add (hh right)).congr fun p => (p.D.nabla_U₂ p.pos p.mem _).symm

theorem Geo.divergence (s : Side) :
    Geo (fun p => p.M.div (p.direction s) p.x) := by
  have h (t u : Side) :=
    (((V1.alpha t).dot (.direction t)).add (((V1.alpha u).dot (.direction u)).left (.var .s))).add
      (((B1.form u false).apply (.direction u) (.direction u)).left (.var .d))
  have hs (t) := (B1.form t false).trace.left ((Coeff.var .d).mul (.var .S))
  cases s
  · refine ((B1.diff.trace.add (hs Side.left)).sub (h Side.left Side.right)).congr fun p => ?_
    exact ((p.D.div_U₁ p.pos p.mem).trans (congrArg (_ - ·) (p.D.Ns p.pos p.mem))).symm
  · refine ((B1.diff.trace.neg.add (hs Side.right)).sub (h Side.right Side.left)).congr fun p => ?_
    exact ((p.D.div_U₂ p.pos p.mem).trans (congrArg (_ - ·) (p.D.Ns' p.pos p.mem))).symm

end Curvature.Initial.Rows
